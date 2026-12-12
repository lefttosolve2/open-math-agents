import OMAStatements.S_oeis_a392469

/-!
# Erdős–Straus multiplier records and a bounded divisor problem

For the displacement factors `u` and `v`, the two-unit-fraction equation is
`u*v = (k*p)^2` with both factors congruent to `-k*p` modulo `4*k-1`.
Only the case in which every prime has some decomposition can require a
uniform estimate. One prime with no decomposition terminates the record
sequence in the published definition. Conversely, in the globally soluble
case a bound at strict records gives a bound at every prime.
-/

namespace OMA.R_oeis_a392469_R1

open OMA.S_oeis_a392469

/-- Under global solubility the square has a suitable factor pair at a logarithmic multiplier. -/
def H1 : Prop := (∀ q : ℕ, q.Prime → ∃ j : ℕ, HasDecomposition q j) →
  ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime → ∃ k u v : ℕ,
    0 < k ∧ (k : ℝ) ≤ C*Real.log p ∧ u*v = (k*p)^2 ∧
    4*k-1 ∣ k*p+u ∧ 4*k-1 ∣ k*p+v

/-- The two congruent factors give positive integral denominators. -/
def H2 : Prop := ∀ p k u v : ℕ, p.Prime → 0 < k → u*v = (k*p)^2 →
    4*k-1 ∣ k*p+u → 4*k-1 ∣ k*p+v → HasDecomposition p k

theorem reconstruct : H2 := by
  intro p k u v hp hk product dx dz
  obtain ⟨x, hx⟩ := dx
  obtain ⟨z, hz⟩ := dz
  have hkp : 0 < k*p := Nat.mul_pos hk hp.pos
  have xpos : 0 < x := by
    by_contra! h
    have : x = 0 := by omega
    have sumpos : 0 < k*p+u := by omega
    rw [hx, this, Nat.mul_zero] at sumpos
    exact Nat.lt_irrefl 0 sumpos
  have zpos : 0 < z := by
    by_contra! h
    have : z = 0 := by omega
    have sumpos : 0 < k*p+v := by omega
    rw [hz, this, Nat.mul_zero] at sumpos
    exact Nat.lt_irrefl 0 sumpos
  have cross : (4*k-1)*((4*k-1)*x*z) = (4*k-1)*(k*p*(x+z)) := by
    calc
      _ = ((4*k-1)*x)*((4*k-1)*z) := by ring
      _ = (k*p+u)*(k*p+v) := by rw [← hx, ← hz]
      _ = k*p*((k*p+u)+(k*p+v)) := by nlinarith only [product]
      _ = _ := by rw [hx, hz]; ring
  have cancel := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4*k-1) cross
  have rat : ((↑(4*k-1) : ℚ)*x*z) = (k:ℚ)*p*(x+z) := by exact_mod_cast cancel
  rw [Nat.cast_sub (by omega : 1 ≤ 4*k)] at rat
  push_cast at rat
  have qk : (k:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have qp : (p:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp.pos)
  have qx : (x:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt xpos)
  have qz : (z:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt zpos)
  have two : (4*(k:ℚ)-1)/(k*p) = 1/x + 1/z := by
    field_simp
    linear_combination rat
  refine ⟨hk, x, z, xpos, zpos, ?_⟩
  calc
    (4:ℚ)/p = (4*(k:ℚ)-1)/(k*p) + 1/(k*p) := by field_simp; ring
    _ = _ := by rw [two]; ring

/-- A prime lacking every decomposition leaves at most finitely many records. -/
theorem bounded_before_obstruction (q : ℕ) (prime : q.Prime) (none : ¬ ∃ j, HasDecomposition q j) :
    type_of% @OMA.S_oeis_a392469.main := by
  classical
  let minimum (p : ℕ) := if w : ∃ j, HasDecomposition p j then Nat.find w else 0
  let B := ∑ p ∈ Finset.range (q+1), minimum p
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := ((B:ℝ)+1)/Real.log 2
  have hc : 0 < C := div_pos (by positivity) hl
  refine ⟨C, hc, ?_⟩
  intro p k rec
  obtain ⟨hp, _, existsK, before, previous⟩ := rec
  have pq : p ≤ q := by
    by_contra! h
    obtain ⟨j, _, hj⟩ := previous q h prime
    exact none ⟨j,hj⟩
  have sol : ∃ j, HasDecomposition p j := ⟨k,existsK⟩
  have least : minimum p = k := by
    have hle := Nat.find_min' sol existsK
    have hge : k ≤ Nat.find sol := by
      by_contra! h
      exact before _ h (Nat.find_spec sol)
    simpa [minimum,sol] using (show Nat.find sol = k by omega)
  have kb : k ≤ B := by
    rw [← least]
    exact Finset.single_le_sum (f:=minimum) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have monotone : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  calc
    (k:ℝ) ≤ (B:ℝ)+1 := by exact_mod_cast (show k ≤ B+1 by omega)
    _ = C*Real.log 2 := by simp [C,hl.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left monotone hc.le

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392469.main := by
  classical
  intro supply convertFactor
  by_cases soluble : ∀ q : ℕ, q.Prime → ∃ j : ℕ, HasDecomposition q j
  · obtain ⟨C, hc, all⟩ := supply soluble
    refine ⟨C,hc,?_⟩
    intro p k rec
    obtain ⟨j,u,v,hj,bound,prod,hu,hv⟩ := all p rec.1
    have yes := convertFactor p j u v rec.1 hj prod hu hv
    have le : k ≤ j := by by_contra! hh; exact rec.2.2.2.1 j hh yes
    exact le_trans (by exact_mod_cast le) bound
  · push Not at soluble
    obtain ⟨q,hprime,hq⟩ := soluble
    exact bounded_before_obstruction q hprime (fun ⟨j,hj⟩ => hq j hj)

/-- With a decomposition at every prime, a record bound controls all primes. -/
theorem uniform_of_records (records : type_of% @OMA.S_oeis_a392469.main)
    (soluble : ∀ q : ℕ, q.Prime → ∃ j : ℕ, HasDecomposition q j) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime → ∃ j : ℕ, HasDecomposition p j ∧ (j:ℝ) ≤ C*Real.log p := by
  classical
  obtain ⟨c,hc,records⟩ := records
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := max c (1/Real.log 2)
  have hcC : c ≤ C := le_max_left _ _
  have hC := lt_of_lt_of_le hc hcC
  refine ⟨C,hC,?_⟩
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp
    let w := soluble p hp
    let k := Nat.find w
    have hk : HasDecomposition p k := Nat.find_spec w
    refine ⟨k,hk,?_⟩
    by_cases small : k < 2
    · have mono : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
      calc
        (k:ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
        _ = (1/Real.log 2)*Real.log 2 := by simp [hl.ne']
        _ ≤ _ := mul_le_mul (le_max_right _ _) mono hl.le hC.le
    · by_cases prev : ∀ q < p, q.Prime → ∃ j < k, HasDecomposition q j
      · have record : IsRecord p k := ⟨hp,by omega,hk,fun _ hj => Nat.find_min w hj,prev⟩
        have logpos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
        exact (records p k record).trans (mul_le_mul_of_nonneg_right hcC logpos.le)
      · push Not at prev
        obtain ⟨q, hqp, hq, no⟩ := prev
        obtain ⟨j,hj,hbound⟩ := ih q hqp hq
        have hkj : k ≤ j := by by_contra! hh; exact no j hh hj
        have mono : Real.log q ≤ Real.log p := Real.log_le_log (by exact_mod_cast hq.pos) (by exact_mod_cast hqp.le)
        exact (show (k:ℝ) ≤ j by exact_mod_cast hkj).trans (hbound.trans (mul_le_mul_of_nonneg_left mono hC.le))

/-- Every decomposition produces a divisor pair, including the cases where p divides 4k-1. -/
theorem factors_of_decomposition {p k : ℕ} (hp : p.Prime) (decomp : HasDecomposition p k) :
    ∃ u v : ℕ, u*v = (k*p)^2 ∧ 4*k-1 ∣ k*p+u ∧ 4*k-1 ∣ k*p+v := by
  obtain ⟨hk,x,z,hx,hz,eq⟩ := decomp
  have qk : (k:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have qp : (p:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp.pos)
  have qx : (x:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hx)
  have qz : (z:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hz)
  have two : (4*(k:ℚ)-1)/(k*p) = 1/x+1/z := by
    calc
      _ = (4:ℚ)/p - 1/(k*p) := by field_simp <;> ring
      _ = _ := by rw [eq]; ring
  field_simp at two
  let A := 4*k-1
  let B := k*p
  have core : A*x*z = B*(x+z) := by
    have rat : ((↑(4*k-1) : ℚ)*x*z) = (k:ℚ)*p*(x+z) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 4*k)]
      push_cast
      linear_combination two
    exact_mod_cast rat
  have bx : B ≤ A*x := by
    by_contra! h
    have lt := Nat.mul_lt_mul_of_pos_right h hz
    have le := Nat.mul_le_mul_left B (show z ≤ x+z by omega)
    omega
  have bz : B ≤ A*z := by
    by_contra! h
    have lt := Nat.mul_lt_mul_of_pos_right h hx
    have le := Nat.mul_le_mul_left B (show x ≤ x+z by omega)
    rw [show A*x*z = A*z*x by ring] at core
    omega
  let u := A*x-B
  let v := A*z-B
  have hu : B+u = A*x := by dsimp [u]; omega
  have hv : B+v = A*z := by dsimp [v]; omega
  refine ⟨u,v,?_,⟨x,hu⟩,⟨z,hv⟩⟩
  change u*v = B^2
  have identity : (B+u)*(B+v) = B*((B+u)+(B+v)) := by
    rw [hu,hv]
    calc
      (A*x)*(A*z) = A*(A*x*z) := by ring
      _ = A*(B*(x+z)) := by rw [core]
      _ = _ := by ring
  nlinarith only [identity]

/-- The bounded factor-pair problem under global solubility is equivalent to the record bound. -/
theorem record_bound_iff_supply : (type_of% @OMA.S_oeis_a392469.main) ↔ H1 := by
  constructor
  · intro records all
    obtain ⟨C,hC,closed⟩ := uniform_of_records records all
    refine ⟨C,hC,?_⟩
    intro p hp
    obtain ⟨k,yes,bound⟩ := closed p hp
    obtain ⟨u,v,prod,du,dv⟩ := factors_of_decomposition hp yes
    exact ⟨k,u,v,yes.1,bound,prod,du,dv⟩
  · intro supply
    exact main supply reconstruct

end OMA.R_oeis_a392469_R1
