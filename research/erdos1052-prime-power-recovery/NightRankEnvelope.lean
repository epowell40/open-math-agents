import NightRankCover

/-! A quadratic exponent bounds the number of all unitary perfect numbers at fixed rank. -/
namespace OMA.PerfectRecovery.Rank

theorem rank_envelope (k : ℕ) (kp : 0<k) : Sparse.RankBound k (2^(10*(k+1)^2)) := by
  let H := 2^(3*k+3)
  have le : 2*k≤2^(k+1) := by
    rw [pow_succ]; have := Nat.lt_two_pow_self (n:=k); omega
  have k1 : k+1≤2^(k+1) := (Nat.lt_two_pow_self (n:=k+1)).le
  have sum : 1+(k+1)*2^k ≤ H := by
    have a := Nat.mul_le_mul_right (2^k) k1
    rw [←pow_add] at a
    have b : 2^(k+1+k)<H := Nat.pow_lt_pow_right (by decide) (by omega : k+1+k<3*k+3)
    omega
  have need : 2*(2*k)^(2^k) ≤ 2^H := by
    calc
      _ ≤ 2*(2^(k+1))^(2^k) := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left le _)
      _ = 2^(1+(k+1)*2^k) := by rw [pow_add 2 1 ((k+1)*2^k),pow_one,pow_mul 2 (k+1) (2^k)]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) sum
  have raw := rank_tree_bound k H kp need
  have small : 2*k+1≤H := by
    have a : 2^(k+1)<H := Nat.pow_lt_pow_right (by decide) (by omega : k+1<3*k+3)
    omega
  have hp : 0<H := by dsimp [H]; positivity
  have width : 1+(2*k+1+H)*(H+1) ≤ 2^(6*k+10) := by
    have w := Nat.mul_le_mul (by omega : 2*k+1+H≤2*H) (by omega : H+1≤2*H)
    have hh : H*H=2^(3*k+3+(3*k+3)) := (pow_add 2 (3*k+3) (3*k+3)).symm
    have id : 2^(6*k+10)=16*(H*H) := by rw [hh,show 6*k+10=4+(3*k+3+(3*k+3)) by omega,pow_add]; norm_num
    rw [id]
    nlinarith [Nat.mul_pos hp hp]
  have total : (1+(2*k+1+H)*(H+1))^k≤2^(10*(k+1)^2) := by
    calc
      _ ≤ (2^(6*k+10))^k := Nat.pow_le_pow_left width _
      _ = 2^((6*k+10)*k) := (pow_mul ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  exact fun K => (raw K).trans total

end OMA.PerfectRecovery.Rank
#print axioms OMA.PerfectRecovery.Rank.rank_envelope
