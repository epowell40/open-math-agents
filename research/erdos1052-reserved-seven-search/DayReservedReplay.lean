import DayReservedExec
import Std.Data.HashMap

/-! Read optional factor and price hints and run the same finite, pure
arithmetic check used in the kernel proofs. The default entry point checks
the original root. A separate sample mode is provided for timing subtrees. -/
open OMA.ReservedSeven.Search

private def pairs : List Nat → Option (List (Nat × Nat))
  | [] => some []
  | a::b::t => (pairs t).map ((a,b) :: ·)
  | [_] => none

def main (args : List String) : IO UInt32 := do
  let file::opts := args | throw (IO.userError "Expected a hint file")
  let sample := opts == ["sample"]
  if !sample && !opts.isEmpty then throw (IO.userError "Unknown replay option")
  let stream ← IO.FS.Handle.mk file .read
  let mut factors : Std.HashMap Nat Nat := {}
  let mut offers : Std.HashMap Nat Offer := {}
  let mut root : Option (Nat × State) := none
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    let kind::rest := line.trimAscii.toString.splitOn " " | throw (IO.userError "Empty record")
    let some vals := rest.mapM String.toNat? | throw (IO.userError "Invalid natural number")
    match kind,vals with
    | "f",[q,d] => factors := factors.insert q d
    | "o",den::k::h::m::c::ps =>
      let some tickets := pairs ps | throw (IO.userError "Incomplete ticket")
      offers := offers.insert den ⟨k,h,m,c,tickets⟩
    | "s",fuel::cut::budget::num::den::free =>
      if root.isSome then throw (IO.userError "Duplicate root")
      root := some (fuel,⟨cut,free,budget,num,den⟩)
    | _,_ => throw (IO.userError "Invalid hint record")
  let some (fuel,s) := root | throw (IO.userError "Missing root")
  if !sample && decide (s≠initial) then throw (IO.userError "Wrong initial state")
  let fac := fun q => match factors[q]? with
    | some d => d
    | none => Nat.gcd q 6541380665835015
  let pick := fun (t : State) => offers[t.den]?
  IO.println s!"Read {factors.size} factor hints and {offers.size} bound hints. Depth {fuel}."
  let accepted := smartWalk fac pick (fun _ => false) fuel s
  IO.println s!"Mode {if sample then "sample" else "original root"}, accepted {accepted}."
  return if accepted then 0 else 1
