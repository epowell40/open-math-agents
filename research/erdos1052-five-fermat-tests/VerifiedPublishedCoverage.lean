import Mathlib

/-! Formal coverage of the eighteen published FermatSearch rectangles and the 189 separate endpoints.
The theorem verifies the coverage geometry. The historical trial outcomes remain external evidence. -/
namespace OMA.PublishedFermatCoverage
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

def levels : Finset ℕ := {20,24,33,34,35}
abbrev Rectangle := ℕ×ℕ×ℕ×ℕ
def records : Finset Rectangle := {(22,23,80000000000000,130000000000000),(22,23,130000000000000,500000000000000),(22,24,3000000000000,4000000000000),(22,24,4000000000000,10000000000000),(22,24,10000000000000,25000000000000),(22,24,60000000000000,80000000000000),(22,25,2000000000000,3000000000000),(22,25,25000000000000,40000000000000),(22,25,40000000000000,60000000000000),(22,31,3,2000000000000),(25,25,3000000000000,250000000000000),(26,26,549755809680,17592186044416),(27,27,2000000000000,3000000000000),(27,27,3000000000000,5000000000000),(28,28,2000000000000,21200000000000),(32,51,2100000000,146500000000),(32,99,3,2100000000),(35,35,1000000000,9000000000000000)}
def inside (n k : ℕ) : Prop := ∃r∈records, r.1≤n ∧ n≤r.2.1 ∧ r.2.2.1≤k ∧ k≤r.2.2.2

private def squareTower (q : ℕ) : ℕ → ℕ
  | 0 => 2%q
  | t+1 => let x:=squareTower q t; x*x%q

private theorem squareTower_eq (q t : ℕ) : squareTower q t=2^(2^t)%q := by
  induction t with
  | zero => simp [squareTower]
  | succ t ih =>
    simp only [squareTower,ih,pow_succ (2:ℕ) t,pow_mul,pow_two]
    exact (Nat.mul_mod _ _ q).symm

theorem endpoints : ∀t∈levels,∀n∈Finset.Icc (t+2) 68,
    (squareTower (2^n+1) t+1)%(2^n+1)≠0 := by decide +kernel

private theorem slot0 {n k : ℕ} (a : 22≤n) (b : n≤23) (c : 80000000000000≤k) (d : k≤130000000000000) : inside n k :=
  ⟨(22,23,80000000000000,130000000000000),by decide,a,b,c,d⟩

private theorem slot1 {n k : ℕ} (a : 22≤n) (b : n≤23) (c : 130000000000000≤k) (d : k≤500000000000000) : inside n k :=
  ⟨(22,23,130000000000000,500000000000000),by decide,a,b,c,d⟩

private theorem slot2 {n k : ℕ} (a : 22≤n) (b : n≤24) (c : 3000000000000≤k) (d : k≤4000000000000) : inside n k :=
  ⟨(22,24,3000000000000,4000000000000),by decide,a,b,c,d⟩

private theorem slot3 {n k : ℕ} (a : 22≤n) (b : n≤24) (c : 4000000000000≤k) (d : k≤10000000000000) : inside n k :=
  ⟨(22,24,4000000000000,10000000000000),by decide,a,b,c,d⟩

private theorem slot4 {n k : ℕ} (a : 22≤n) (b : n≤24) (c : 10000000000000≤k) (d : k≤25000000000000) : inside n k :=
  ⟨(22,24,10000000000000,25000000000000),by decide,a,b,c,d⟩

private theorem slot5 {n k : ℕ} (a : 22≤n) (b : n≤24) (c : 60000000000000≤k) (d : k≤80000000000000) : inside n k :=
  ⟨(22,24,60000000000000,80000000000000),by decide,a,b,c,d⟩

private theorem slot6 {n k : ℕ} (a : 22≤n) (b : n≤25) (c : 2000000000000≤k) (d : k≤3000000000000) : inside n k :=
  ⟨(22,25,2000000000000,3000000000000),by decide,a,b,c,d⟩

private theorem slot7 {n k : ℕ} (a : 22≤n) (b : n≤25) (c : 25000000000000≤k) (d : k≤40000000000000) : inside n k :=
  ⟨(22,25,25000000000000,40000000000000),by decide,a,b,c,d⟩

private theorem slot8 {n k : ℕ} (a : 22≤n) (b : n≤25) (c : 40000000000000≤k) (d : k≤60000000000000) : inside n k :=
  ⟨(22,25,40000000000000,60000000000000),by decide,a,b,c,d⟩

private theorem slot9 {n k : ℕ} (a : 22≤n) (b : n≤31) (c : 3≤k) (d : k≤2000000000000) : inside n k :=
  ⟨(22,31,3,2000000000000),by decide,a,b,c,d⟩

private theorem slot10 {n k : ℕ} (a : 25≤n) (b : n≤25) (c : 3000000000000≤k) (d : k≤250000000000000) : inside n k :=
  ⟨(25,25,3000000000000,250000000000000),by decide,a,b,c,d⟩

private theorem slot11 {n k : ℕ} (a : 26≤n) (b : n≤26) (c : 549755809680≤k) (d : k≤17592186044416) : inside n k :=
  ⟨(26,26,549755809680,17592186044416),by decide,a,b,c,d⟩

private theorem slot12 {n k : ℕ} (a : 27≤n) (b : n≤27) (c : 2000000000000≤k) (d : k≤3000000000000) : inside n k :=
  ⟨(27,27,2000000000000,3000000000000),by decide,a,b,c,d⟩

private theorem slot13 {n k : ℕ} (a : 27≤n) (b : n≤27) (c : 3000000000000≤k) (d : k≤5000000000000) : inside n k :=
  ⟨(27,27,3000000000000,5000000000000),by decide,a,b,c,d⟩

private theorem slot14 {n k : ℕ} (a : 28≤n) (b : n≤28) (c : 2000000000000≤k) (d : k≤21200000000000) : inside n k :=
  ⟨(28,28,2000000000000,21200000000000),by decide,a,b,c,d⟩

private theorem slot15 {n k : ℕ} (a : 32≤n) (b : n≤51) (c : 2100000000≤k) (d : k≤146500000000) : inside n k :=
  ⟨(32,51,2100000000,146500000000),by decide,a,b,c,d⟩

private theorem slot16 {n k : ℕ} (a : 32≤n) (b : n≤99) (c : 3≤k) (d : k≤2100000000) : inside n k :=
  ⟨(32,99,3,2100000000),by decide,a,b,c,d⟩

private theorem slot17 {n k : ℕ} (a : 35≤n) (b : n≤35) (c : 1000000000≤k) (d : k≤9000000000000000) : inside n k :=
  ⟨(35,35,1000000000,9000000000000000),by decide,a,b,c,d⟩

private theorem band22 {k : ℕ} (lo : 3≤k) (hi : k≤140737488355327) : inside 22 k := by
  by_cases h9 : k≤2000000000000
  · exact slot9 (by decide) (by decide) (by omega) h9
  by_cases h6 : k≤3000000000000
  · exact slot6 (by decide) (by decide) (by omega) h6
  by_cases h2 : k≤4000000000000
  · exact slot2 (by decide) (by decide) (by omega) h2
  by_cases h3 : k≤10000000000000
  · exact slot3 (by decide) (by decide) (by omega) h3
  by_cases h4 : k≤25000000000000
  · exact slot4 (by decide) (by decide) (by omega) h4
  by_cases h7 : k≤40000000000000
  · exact slot7 (by decide) (by decide) (by omega) h7
  by_cases h8 : k≤60000000000000
  · exact slot8 (by decide) (by decide) (by omega) h8
  by_cases h5 : k≤80000000000000
  · exact slot5 (by decide) (by decide) (by omega) h5
  by_cases h0 : k≤130000000000000
  · exact slot0 (by decide) (by decide) (by omega) h0
  exact slot1 (by decide) (by decide) (by omega) (by omega)

private theorem band23 {k : ℕ} (lo : 3≤k) (hi : k≤70368744177663) : inside 23 k := by
  by_cases h9 : k≤2000000000000
  · exact slot9 (by decide) (by decide) (by omega) h9
  by_cases h6 : k≤3000000000000
  · exact slot6 (by decide) (by decide) (by omega) h6
  by_cases h2 : k≤4000000000000
  · exact slot2 (by decide) (by decide) (by omega) h2
  by_cases h3 : k≤10000000000000
  · exact slot3 (by decide) (by decide) (by omega) h3
  by_cases h4 : k≤25000000000000
  · exact slot4 (by decide) (by decide) (by omega) h4
  by_cases h7 : k≤40000000000000
  · exact slot7 (by decide) (by decide) (by omega) h7
  by_cases h8 : k≤60000000000000
  · exact slot8 (by decide) (by decide) (by omega) h8
  exact slot5 (by decide) (by decide) (by omega) (by omega)

private theorem band24 {k : ℕ} (lo : 3≤k) (hi : k≤35184372088831) : inside 24 k := by
  by_cases h9 : k≤2000000000000
  · exact slot9 (by decide) (by decide) (by omega) h9
  by_cases h6 : k≤3000000000000
  · exact slot6 (by decide) (by decide) (by omega) h6
  by_cases h2 : k≤4000000000000
  · exact slot2 (by decide) (by decide) (by omega) h2
  by_cases h3 : k≤10000000000000
  · exact slot3 (by decide) (by decide) (by omega) h3
  by_cases h4 : k≤25000000000000
  · exact slot4 (by decide) (by decide) (by omega) h4
  exact slot7 (by decide) (by decide) (by omega) (by omega)

private theorem band25 {k : ℕ} (lo : 3≤k) (hi : k≤17592186044415) : inside 25 k := by
  by_cases h9 : k≤2000000000000
  · exact slot9 (by decide) (by decide) (by omega) h9
  by_cases h6 : k≤3000000000000
  · exact slot6 (by decide) (by decide) (by omega) h6
  exact slot10 (by decide) (by decide) (by omega) (by omega)

private theorem band26 {k : ℕ} (lo : 3≤k) (hi : k≤8796093022207) : inside 26 k := by
  by_cases h9 : k≤2000000000000
  · exact slot9 (by decide) (by decide) (by omega) h9
  exact slot11 (by decide) (by decide) (by omega) (by omega)

private theorem band27 {k : ℕ} (lo : 3≤k) (hi : k≤4398046511103) : inside 27 k := by
  by_cases h9 : k≤2000000000000
  · exact slot9 (by decide) (by decide) (by omega) h9
  by_cases h12 : k≤3000000000000
  · exact slot12 (by decide) (by decide) (by omega) h12
  exact slot13 (by decide) (by decide) (by omega) (by omega)

private theorem band28 {k : ℕ} (lo : 3≤k) (hi : k≤2199023255551) : inside 28 k := by
  by_cases h9 : k≤2000000000000
  · exact slot9 (by decide) (by decide) (by omega) h9
  exact slot14 (by decide) (by decide) (by omega) (by omega)

private theorem band29 {k : ℕ} (lo : 3≤k) (hi : k≤1099511627775) : inside 29 k := by
  exact slot9 (by decide) (by decide) (by omega) (by omega)

private theorem band30 {k : ℕ} (lo : 3≤k) (hi : k≤549755813887) : inside 30 k := by
  exact slot9 (by decide) (by decide) (by omega) (by omega)

private theorem band31 {k : ℕ} (lo : 3≤k) (hi : k≤274877906943) : inside 31 k := by
  exact slot9 (by decide) (by decide) (by omega) (by omega)

private theorem band32 {k : ℕ} (lo : 3≤k) (hi : k≤137438953471) : inside 32 k := by
  by_cases h16 : k≤2100000000
  · exact slot16 (by decide) (by decide) (by omega) h16
  exact slot15 (by decide) (by decide) (by omega) (by omega)

private theorem band33 {k : ℕ} (lo : 3≤k) (hi : k≤68719476735) : inside 33 k := by
  by_cases h16 : k≤2100000000
  · exact slot16 (by decide) (by decide) (by omega) h16
  exact slot15 (by decide) (by decide) (by omega) (by omega)

private theorem band34 {k : ℕ} (lo : 3≤k) (hi : k≤34359738367) : inside 34 k := by
  by_cases h16 : k≤2100000000
  · exact slot16 (by decide) (by decide) (by omega) h16
  exact slot15 (by decide) (by decide) (by omega) (by omega)

private theorem band35 {k : ℕ} (lo : 3≤k) (hi : k≤17179869183) : inside 35 k := by
  by_cases h16 : k≤2100000000
  · exact slot16 (by decide) (by decide) (by omega) h16
  exact slot17 (by decide) (by decide) (by omega) (by omega)

private theorem band36 {k : ℕ} (lo : 3≤k) (hi : k≤8589934591) : inside 36 k := by
  by_cases h16 : k≤2100000000
  · exact slot16 (by decide) (by decide) (by omega) h16
  exact slot15 (by decide) (by decide) (by omega) (by omega)

private theorem band37 {k : ℕ} (lo : 3≤k) (hi : k≤4294967295) : inside 37 k := by
  by_cases h16 : k≤2100000000
  · exact slot16 (by decide) (by decide) (by omega) h16
  exact slot15 (by decide) (by decide) (by omega) (by omega)

private theorem band38 {k : ℕ} (lo : 3≤k) (hi : k≤2147483647) : inside 38 k := by
  by_cases h16 : k≤2100000000
  · exact slot16 (by decide) (by decide) (by omega) h16
  exact slot15 (by decide) (by decide) (by omega) (by omega)

private theorem band39 {k : ℕ} (lo : 3≤k) (hi : k≤1073741823) : inside 39 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band40 {k : ℕ} (lo : 3≤k) (hi : k≤536870911) : inside 40 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band41 {k : ℕ} (lo : 3≤k) (hi : k≤268435455) : inside 41 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band42 {k : ℕ} (lo : 3≤k) (hi : k≤134217727) : inside 42 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band43 {k : ℕ} (lo : 3≤k) (hi : k≤67108863) : inside 43 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band44 {k : ℕ} (lo : 3≤k) (hi : k≤33554431) : inside 44 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band45 {k : ℕ} (lo : 3≤k) (hi : k≤16777215) : inside 45 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band46 {k : ℕ} (lo : 3≤k) (hi : k≤8388607) : inside 46 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band47 {k : ℕ} (lo : 3≤k) (hi : k≤4194303) : inside 47 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band48 {k : ℕ} (lo : 3≤k) (hi : k≤2097151) : inside 48 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band49 {k : ℕ} (lo : 3≤k) (hi : k≤1048575) : inside 49 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band50 {k : ℕ} (lo : 3≤k) (hi : k≤524287) : inside 50 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band51 {k : ℕ} (lo : 3≤k) (hi : k≤262143) : inside 51 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band52 {k : ℕ} (lo : 3≤k) (hi : k≤131071) : inside 52 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band53 {k : ℕ} (lo : 3≤k) (hi : k≤65535) : inside 53 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band54 {k : ℕ} (lo : 3≤k) (hi : k≤32767) : inside 54 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band55 {k : ℕ} (lo : 3≤k) (hi : k≤16383) : inside 55 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band56 {k : ℕ} (lo : 3≤k) (hi : k≤8191) : inside 56 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band57 {k : ℕ} (lo : 3≤k) (hi : k≤4095) : inside 57 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band58 {k : ℕ} (lo : 3≤k) (hi : k≤2047) : inside 58 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band59 {k : ℕ} (lo : 3≤k) (hi : k≤1023) : inside 59 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band60 {k : ℕ} (lo : 3≤k) (hi : k≤511) : inside 60 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band61 {k : ℕ} (lo : 3≤k) (hi : k≤255) : inside 61 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band62 {k : ℕ} (lo : 3≤k) (hi : k≤127) : inside 62 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band63 {k : ℕ} (lo : 3≤k) (hi : k≤63) : inside 63 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band64 {k : ℕ} (lo : 3≤k) (hi : k≤31) : inside 64 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band65 {k : ℕ} (lo : 3≤k) (hi : k≤15) : inside 65 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band66 {k : ℕ} (lo : 3≤k) (hi : k≤7) : inside 66 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band67 {k : ℕ} (lo : 3≤k) (hi : k≤3) : inside 67 k := by
  exact slot16 (by decide) (by decide) (by omega) (by omega)

private theorem band68 {k : ℕ} (lo : 3≤k) (hi : k≤1) : inside 68 k := by
  omega

theorem searched_rectangle {n k : ℕ} (lo : 22≤n) (hi : n≤68) (many : 3≤k) (cap : k*2^n+1≤2^69) :
    inside n k := by
  have bound : k≤(2^69-1)/2^n := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  interval_cases n
  · exact band22 many bound
  · exact band23 many bound
  · exact band24 many bound
  · exact band25 many bound
  · exact band26 many bound
  · exact band27 many bound
  · exact band28 many bound
  · exact band29 many bound
  · exact band30 many bound
  · exact band31 many bound
  · exact band32 many bound
  · exact band33 many bound
  · exact band34 many bound
  · exact band35 many bound
  · exact band36 many bound
  · exact band37 many bound
  · exact band38 many bound
  · exact band39 many bound
  · exact band40 many bound
  · exact band41 many bound
  · exact band42 many bound
  · exact band43 many bound
  · exact band44 many bound
  · exact band45 many bound
  · exact band46 many bound
  · exact band47 many bound
  · exact band48 many bound
  · exact band49 many bound
  · exact band50 many bound
  · exact band51 many bound
  · exact band52 many bound
  · exact band53 many bound
  · exact band54 many bound
  · exact band55 many bound
  · exact band56 many bound
  · exact band57 many bound
  · exact band58 many bound
  · exact band59 many bound
  · exact band60 many bound
  · exact band61 many bound
  · exact band62 many bound
  · exact band63 many bound
  · exact band64 many bound
  · exact band65 many bound
  · exact band66 many bound
  · exact band67 many bound
  · exact band68 many bound

theorem factor_in_records {t q : ℕ} (idx : t∈levels) (prime : q.Prime) (cap : q≤2^69)
    (hit : q∣Nat.fermatNumber t) :
    ∃n k : ℕ,t+2≤n ∧ n≤68 ∧ Odd k ∧ q=k*2^n+1 ∧ inside n k := by
  have tl : 20≤t := by simp only [levels,mem_insert,mem_singleton] at idx; omega
  obtain ⟨a,form⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) prime hit
  have pos : a≠0 := by rintro rfl; simp at form; exact prime.ne_one form
  obtain ⟨u,k,odd,split⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=a) pos 2 (by decide)
  let n := t+2+u
  have exp : q=k*2^n+1 := by rw [form,split]; dsimp [n]; rw [pow_add]; ring
  have low : t+2≤n := by dsimp [n]; omega
  have kp : 0<k := by omega
  have high : n≤68 := by
    by_contra! bad
    have p := Nat.pow_le_pow_right (n:=2) (by decide) (show 69≤n by omega)
    have le : 2^n≤k*2^n := Nat.le_mul_of_pos_left _ kp
    omega
  have many : 3≤k := by
    by_contra! small
    have one : k=1 := by omega
    have eq : q=2^n+1 := by simpa only [one,one_mul] using exp
    have no := endpoints t idx n (Finset.mem_Icc.mpr ⟨low,high⟩)
    rw [←eq,squareTower_eq,Nat.mod_add_mod] at no
    exact no (Nat.mod_eq_zero_of_dvd hit)
  exact ⟨n,k,low,high,Nat.odd_iff.mpr (by omega),exp,searched_rectangle (by omega) high many (exp ▸ cap)⟩
end OMA.PublishedFermatCoverage
#print axioms OMA.PublishedFermatCoverage.endpoints
#print axioms OMA.PublishedFermatCoverage.searched_rectangle
#print axioms OMA.PublishedFermatCoverage.factor_in_records
