import Init.Data.Nat.Gcd

/-! Arithmetic for checking a succession of blocks using only Lean's core. -/
namespace OMA.FermatEngine

def tower (q : Nat) : Nat → Nat
  | 0 => 2%q
  | t+1 => let x := tower q t; (x*x)%q
def cell (t q : Nat) : Bool :=
  let d := Nat.gcd q 384261327324253070792183691221959345
  decide (1<d ∧ d<q) || decide (tower q t+1≠q)
def scan (t stride : Nat) : Nat → Nat → Bool
  | 0,_ => true
  | n+1,q => cell t q && scan t stride n (q+stride)
def blockProduct (s : Nat) : Nat → Nat → Nat
  | 0,q => q
  | h+1,q => blockProduct s h q * blockProduct s h (q+s*2^h)
def batchCell (t q s h : Nat) : Bool :=
  let m := blockProduct s h q
  decide (Nat.gcd m (tower m t+1)<q)
def blocks (t s h : Nat) : Nat → Nat → Bool
  | 0,_ => true
  | n+1,q => (batchCell t q s h || scan t s (2^h) q) && blocks t s h n (q+s*2^h)

end OMA.FermatEngine
