import OMAReductions.R_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube_R1
import Mathlib

/-!
# Morrison–Noel lower bound for 4-neighbour bootstrap percolation

Algebra of the weight `w` and the Vandermonde support space,
after Morrison–Noel, arXiv:1506.04686, §§2–3 and the appendix.
-/

noncomputable section
open scoped Classical
open Polynomial Module Finset

namespace BootstrapMN

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
open OMA.R_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube_R1

/-! ## The Morrison–Noel weight -/

/-- `w(r,d)` as in Morrison–Noel (2018), Theorem 1.6. -/
def w (r d : ℕ) : ℕ :=
  r * 2 ^ (r - 1) +
    ∑ j ∈ Icc 1 (r - 1), Nat.choose (d - j - 1) (r - j) * j * 2 ^ (j - 1)

def wTerm (r d j : ℕ) : ℕ :=
  Nat.choose (d - j - 1) (r - j) * j * 2 ^ (j - 1)

lemma w_eq_term (r d : ℕ) :
    w r d = r * 2 ^ (r - 1) + ∑ j ∈ Icc 1 (r - 1), wTerm r d j := rfl

lemma w_zero_left (d : ℕ) : w 0 d = 0 := by
  simp [w]

lemma Icc_one_zero : Icc 1 0 = (∅ : Finset ℕ) := by
  ext x; simp

lemma w_one (d : ℕ) : w 1 d = 1 := by
  simp [w, Icc_one_zero]

lemma w_eq_when_eq (d : ℕ) : w d d = d * 2 ^ (d - 1) := by
  unfold w
  have hsum :
      (∑ j ∈ Icc 1 (d - 1), Nat.choose (d - j - 1) (d - j) * j * 2 ^ (j - 1)) = 0 := by
    refine sum_eq_zero ?_
    intro j hj
    have : Nat.choose (d - j - 1) (d - j) = 0 := by
      refine Nat.choose_eq_zero_of_lt ?_
      have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
      have hjd : j ≤ d - 1 := (mem_Icc.mp hj).2
      have hd : 1 ≤ d := le_trans hj1 (le_trans hjd (Nat.sub_le _ _))
      have hjlt : j < d := lt_of_le_of_lt hjd (Nat.sub_lt (by omega) Nat.one_pos)
      have : 0 < d - j := Nat.sub_pos_of_lt hjlt
      omega
    simp [this]
  simp [hsum]

lemma wTerm_add {r d j : ℕ} (hrd : r ≤ d) (hr : 1 ≤ r) (hj1 : 1 ≤ j) (hj : j ≤ r - 2) :
    wTerm r (d + 1) j = wTerm r d j + wTerm (r - 1) d j := by
  have hjlt : j < r := by omega
  have hle : j + 1 ≤ d := by omega
  have hidx : (r - 1) - j = r - j - 1 := by omega
  have hdj : (d + 1) - j - 1 = d - j := by omega
  have hpas :
      Nat.choose (d - j) (r - j) =
        Nat.choose (d - j - 1) (r - j - 1) + Nat.choose (d - j - 1) (r - j) := by
    have hn : d - j - 1 + 1 = d - j := by omega
    have hk : r - j - 1 + 1 = r - j := by omega
    simpa [hn, hk] using (Nat.choose_succ_succ (d - j - 1) (r - j - 1))
  unfold wTerm
  rw [hdj, hidx, hpas]
  ring

lemma Icc_split_last {r : ℕ} (hr : 2 ≤ r) :
    Icc 1 (r - 1) = insert (r - 1) (Icc 1 (r - 2)) := by
  ext j
  simp only [mem_insert, mem_Icc]
  omega

lemma not_mem_Icc_pred {r : ℕ} (hr : 2 ≤ r) :
    r - 1 ∉ Icc 1 (r - 2) := by
  simp [mem_Icc]; omega

lemma pow_r_sub_two {r : ℕ} (hr : 1 ≤ r) : r - 1 - 1 = r - 2 := by omega

lemma wTerm_last_succ {r d : ℕ} (hr : 1 ≤ r) :
    wTerm r (d + 1) (r - 1) = (d + 1 - r) * (r - 1) * 2 ^ (r - 2) := by
  have hrj : r - (r - 1) = 1 := by omega
  have hidx : (d + 1) - (r - 1) - 1 = d + 1 - r := by omega
  have hpow := pow_r_sub_two hr
  unfold wTerm
  rw [hrj, hidx, hpow, Nat.choose_one_right]

lemma wTerm_last {r d : ℕ} (hr : 1 ≤ r) :
    wTerm r d (r - 1) = (d - r) * (r - 1) * 2 ^ (r - 2) := by
  have hrj : r - (r - 1) = 1 := by omega
  have hidx : d - (r - 1) - 1 = d - r := by omega
  have hpow := pow_r_sub_two hr
  unfold wTerm
  rw [hrj, hidx, hpow, Nat.choose_one_right]

lemma wTerm_last_diff {r d : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d) :
    wTerm r (d + 1) (r - 1) = wTerm r d (r - 1) + (r - 1) * 2 ^ (r - 2) := by
  rw [wTerm_last_succ hr, wTerm_last hr]
  have : d + 1 - r = (d - r) + 1 := by omega
  rw [this, add_mul, one_mul, add_mul]

lemma w_succ {r d : ℕ} (hr : 0 < r) (hrd : r ≤ d) :
    w r (d + 1) = w r d + w (r - 1) d := by
  by_cases h1 : r = 1
  · subst h1
    simp [w_one, w_zero_left]
  · have hr2 : 2 ≤ r := by omega
    have hnot := not_mem_Icc_pred hr2
    have hr1 : r - 1 - 1 = r - 2 := by omega
    have hmid :
        (∑ j ∈ Icc 1 (r - 2), wTerm r (d + 1) j) =
          (∑ j ∈ Icc 1 (r - 2), wTerm r d j) +
            ∑ j ∈ Icc 1 (r - 2), wTerm (r - 1) d j := by
      rw [← sum_add_distrib]
      refine sum_congr rfl ?_
      intro j hj
      exact wTerm_add hrd (by omega) (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
    rw [w_eq_term, w_eq_term, w_eq_term (r - 1)]
    rw [Icc_split_last hr2, sum_insert hnot, sum_insert hnot]
    rw [hmid, wTerm_last_diff (by omega) hrd, hr1]
    abel

/-! ## The r = 4 polynomial identity -/

lemma nat_factorial_three_mul {n : ℕ} (h : 3 ≤ n) :
    n.factorial = n * (n - 1) * (n - 2) * (n - 3).factorial := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 3) h)
  have hn1 : n - 1 ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.pred_le_pred h))
  have hn2 : n - 2 ≠ 0 := by
    have : 1 ≤ n - 2 := by omega
    exact Nat.ne_of_gt this
  have e1 : n * (n - 1).factorial = n.factorial := Nat.mul_factorial_pred hn0
  have e2 : (n - 1) * (n - 2).factorial = (n - 1).factorial := Nat.mul_factorial_pred hn1
  have e3 : (n - 2) * (n - 3).factorial = (n - 2).factorial := Nat.mul_factorial_pred hn2
  rw [← e1, ← e2, ← e3]
  ring

lemma cast_choose_three (n : ℕ) :
    (n.choose 3 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6 := by
  rcases le_or_gt 3 n with h | h
  · have h6 : (3 : ℕ).factorial = 6 := by decide
    have hcast : (n.choose 3 : ℚ) = (n.factorial : ℚ) / ((3 : ℕ).factorial * (n - 3).factorial) :=
      Nat.cast_choose (K := ℚ) h
    rw [hcast, h6]
    have hf : (n.factorial : ℚ) =
        (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n - 3).factorial : ℚ) := by
      have := nat_factorial_three_mul h
      have h1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := Nat.cast_sub (by omega)
      have h2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := Nat.cast_sub (by omega)
      calc
        (n.factorial : ℚ) = (n * (n - 1) * (n - 2) * (n - 3).factorial : ℕ) := by exact_mod_cast this
        _ = (n : ℚ) * (n - 1 : ℕ) * (n - 2 : ℕ) * (n - 3).factorial := by push_cast; ring
        _ = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * (n - 3).factorial := by rw [h1, h2]
    rw [hf]
    field_simp
    ring
  · have : n.choose 3 = 0 := Nat.choose_eq_zero_of_lt h
    have hr : (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) = 0 := by
      have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    simp [this, hr]

lemma six_mul_w4_nat {d : ℕ} (hd : 4 ≤ d) :
    6 * w 4 d = d * (d ^ 2 + 3 * d + 14) + 24 := by
  suffices h : ((6 * w 4 d : ℕ) : ℚ) = ((d * (d ^ 2 + 3 * d + 14) + 24 : ℕ) : ℚ) by
    exact_mod_cast h
  have hI : Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by
    ext j; simp [mem_Icc]; omega
  have hid1 : d - 1 - 1 = d - 2 := by omega
  have hid2 : d - 2 - 1 = d - 3 := by omega
  have hid3 : d - 3 - 1 = d - 4 := by omega
  have hw : (w 4 d : ℚ) =
      32 + (Nat.choose (d - 2) 3 : ℚ) + 4 * (Nat.choose (d - 3) 2 : ℚ)
        + 12 * (Nat.choose (d - 4) 1 : ℚ) := by
    unfold w
    simp [hI, hid1, hid2, hid3, Nat.choose_one_right]
    ring
  have c2 : (Nat.choose (d - 3) 2 : ℚ) = ((d : ℚ) - 3) * ((d : ℚ) - 4) / 2 := by
    have h0 := Nat.cast_choose_two (K := ℚ) (d - 3)
    have h1 : ((d - 3 : ℕ) : ℚ) = (d : ℚ) - 3 := Nat.cast_sub (by omega)
    rw [h1] at h0
    have : ((d : ℚ) - 3) * ((d : ℚ) - 3 - 1) / 2 =
        ((d : ℚ) - 3) * ((d : ℚ) - 4) / 2 := by ring
    rwa [this] at h0
  have c3 : (Nat.choose (d - 2) 3 : ℚ) =
      ((d : ℚ) - 2) * ((d : ℚ) - 3) * ((d : ℚ) - 4) / 6 := by
    have h0 := cast_choose_three (d - 2)
    have h2 : ((d - 2 : ℕ) : ℚ) = (d : ℚ) - 2 := Nat.cast_sub (by omega)
    rw [h2] at h0
    have : ((d : ℚ) - 2) * ((d : ℚ) - 2 - 1) * ((d : ℚ) - 2 - 2) / 6 =
        ((d : ℚ) - 2) * ((d : ℚ) - 3) * ((d : ℚ) - 4) / 6 := by ring
    rwa [this] at h0
  have c1 : (Nat.choose (d - 4) 1 : ℚ) = (d : ℚ) - 4 := by
    rw [Nat.choose_one_right]
    exact Nat.cast_sub (by omega)
  have hw' : (w 4 d : ℚ) =
      32 + ((d : ℚ) - 2) * ((d : ℚ) - 3) * ((d : ℚ) - 4) / 6
        + 4 * (((d : ℚ) - 3) * ((d : ℚ) - 4) / 2)
        + 12 * ((d : ℚ) - 4) := by
    rw [hw, c3, c2, c1]
  have : (6 : ℚ) * (w 4 d : ℚ) =
      (d : ℚ) * ((d : ℚ) ^ 2 + 3 * (d : ℚ) + 14) + 24 := by
    rw [hw']; ring
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this

lemma nat_div_le_iff_le_mul_add_pred {n m k : ℕ} (hk : 0 < k) :
    n / k ≤ m ↔ n ≤ m * k + (k - 1) := by
  constructor
  · intro h
    have hn : n = n / k * k + n % k := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    have hmod : n % k ≤ k - 1 := Nat.le_pred_of_lt (Nat.mod_lt n hk)
    calc
      n = n / k * k + n % k := hn
      _ ≤ m * k + (k - 1) := by gcongr
  · intro h
    have hmul : m * k + k = (m + 1) * k := by ring
    have hlt : n < (m + 1) * k := by
      have : n ≤ m * k + (k - 1) := h
      have : m * k + (k - 1) < m * k + k :=
        Nat.add_lt_add_left (Nat.sub_lt hk (by decide)) _
      rw [← hmul]
      exact lt_of_le_of_lt ‹n ≤ m * k + (k - 1)› this
    have : n / k < m + 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hlt)
    exact Nat.lt_succ_iff.mp this

lemma ceil_bound_from_weight {d m : ℕ} (hd : 4 ≤ d) (h : w 4 d ≤ 4 * m) :
    (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1 ≤ m := by
  have hid := six_mul_w4_nat hd
  have h6 : d * (d ^ 2 + 3 * d + 14) + 24 ≤ 24 * m := by
    have hwle : 6 * w 4 d ≤ 6 * (4 * m) := Nat.mul_le_mul_left 6 h
    rw [hid] at hwle
    have heq : 6 * (4 * m) = 24 * m := by ring
    rwa [heq] at hwle
  have hw4 : 4 ≤ w 4 d := by
    have : 24 ≤ 6 * w 4 d := by rw [hid]; omega
    omega
  have hm : 1 ≤ m := by
    have : 4 ≤ 4 * m := le_trans hw4 h
    omega
  have h24 : d * (d ^ 2 + 3 * d + 14) ≤ 24 * (m - 1) := by omega
  have hdiv : (d * (d ^ 2 + 3 * d + 14) + 23) / 24 ≤ m - 1 := by
    exact (nat_div_le_iff_le_mul_add_pred (by omega : 0 < 24)).2 (by omega)
  omega

/-! ## Support space (appendix to Lemma 3.3) -/

def coordSupport {k : ℕ} (x : Fin k → ℚ) : Finset (Fin k) :=
  univ.filter (fun i => x i ≠ 0)

def GoodSpace (k ℓ : ℕ) (X : Submodule ℚ (Fin k → ℚ)) : Prop :=
  Module.finrank ℚ X = k - ℓ ∧
  ∀ x : Fin k → ℚ, x ∈ X → x ≠ 0 → ℓ + 1 ≤ (coordSupport x).card

def evalCoords {k n : ℕ} (α : Fin k → ℚ) :
    degreeLT ℚ n →ₗ[ℚ] (Fin k → ℚ) where
  toFun p i := (p : ℚ[X]).eval (α i)
  map_add' p q := by ext i; simp
  map_smul' a p := by ext i; simp

lemma evalCoords_injective {k n : ℕ} (hnk : n ≤ k) {α : Fin k → ℚ}
    (hα : Function.Injective α) :
    Function.Injective (evalCoords (k := k) (n := n) α) := by
  intro p q h
  apply Subtype.ext
  set r := (p : ℚ[X]) - (q : ℚ[X])
  have hr_mem : r ∈ degreeLT ℚ n := Submodule.sub_mem _ p.property q.property
  have hvan : ∀ i : Fin k, r.eval (α i) = 0 := by
    intro i
    have hi := congrFun h i
    simp [evalCoords] at hi
    simp [r, hi]
  by_contra hne
  have rne : r ≠ 0 := by
    intro hz
    exact hne (sub_eq_zero.mp hz)
  have hdeg : r.natDegree < n :=
    (Polynomial.natDegree_lt_iff_degree_lt rne).2 (mem_degreeLT.mp hr_mem)
  have hroots : (univ.image α).card ≤ r.natDegree := by
    have hsub : (univ.image α).val ⊆ r.roots := by
      intro x hx
      have hx' : x ∈ univ.image α := by
        simpa [Multiset.mem_coe] using hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx'
      have : r.IsRoot (α i) := by
        rw [Polynomial.IsRoot.def]
        exact hvan i
      exact (Polynomial.mem_roots rne).2 this
    exact Polynomial.card_le_degree_of_subset_roots hsub
  have hcard : (univ.image α).card = k := by
    rw [card_image_of_injective _ hα, card_univ, Fintype.card_fin]
  omega

lemma finrank_degreeLT (n : ℕ) : Module.finrank ℚ (degreeLT ℚ n) = n := by
  have e := degreeLTEquiv ℚ n
  have : Module.finrank ℚ (Fin n → ℚ) = n := Module.finrank_fin_fun ℚ
  exact (LinearEquiv.finrank_eq e).trans this

lemma degreeLT_zero : degreeLT ℚ 0 = ⊥ := by
  ext q
  constructor
  · intro h
    have hd : q.degree < 0 := mem_degreeLT.mp h
    have : q.degree = ⊥ := Nat.WithBot.lt_zero_iff.1 hd
    exact (Submodule.mem_bot (R := ℚ)).mpr (degree_eq_bot.mp this)
  · intro h
    have : q = 0 := (Submodule.mem_bot (R := ℚ)).mp h
    rw [mem_degreeLT, this, degree_zero]
    exact WithBot.bot_lt_coe (0 : ℕ)

lemma exists_goodSpace {k ℓ : ℕ} (h : ℓ ≤ k) :
    ∃ X : Submodule ℚ (Fin k → ℚ), GoodSpace k ℓ X := by
  let α : Fin k → ℚ := fun i => (i : ℚ)
  have hα : Function.Injective α := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective (R := ℚ) hij)
  let ev := evalCoords (k := k) (n := k - ℓ) α
  have hinj : Function.Injective ev :=
    evalCoords_injective (Nat.sub_le k ℓ) hα
  refine ⟨LinearMap.range ev, ?_⟩
  constructor
  · have : FiniteDimensional ℚ (degreeLT ℚ (k - ℓ)) :=
      LinearEquiv.finiteDimensional (degreeLTEquiv ℚ (k - ℓ)).symm
    exact (LinearMap.finrank_range_of_inj hinj).trans (finrank_degreeLT (k - ℓ))
  · intro x hx hx0
    obtain ⟨p, rfl⟩ := LinearMap.mem_range.mp hx
    have hp0 : p ≠ 0 := by
      intro hp
      apply hx0
      subst hp
      ext i
      simp [evalCoords]
    have rne : (p : ℚ[X]) ≠ 0 := fun hz => hp0 (Subtype.ext hz)
    have hn0 : k - ℓ ≠ 0 := by
      intro h0
      have : p = 0 := by
        have hp : (p : ℚ[X]) ∈ degreeLT ℚ 0 := by simpa [h0] using p.property
        have : (p : ℚ[X]) = 0 := by
          simpa [degreeLT_zero, Submodule.mem_bot] using hp
        exact Subtype.ext this
      exact hp0 this
    have hdeg' : (p : ℚ[X]).natDegree < k - ℓ :=
      (Polynomial.natDegree_lt_iff_degree_lt rne).2 (mem_degreeLT.mp p.property)
    let Z := univ.filter (fun i : Fin k => (p : ℚ[X]).eval (α i) = 0)
    have hZroots : (Z.image α).val ⊆ (p : ℚ[X]).roots := by
      intro x hx
      have hx' : x ∈ Z.image α := by simpa [Multiset.mem_coe] using hx
      obtain ⟨i, hiZ, rfl⟩ := mem_image.mp hx'
      have : (p : ℚ[X]).IsRoot (α i) := by
        rw [Polynomial.IsRoot.def]
        exact (mem_filter.mp hiZ).2
      exact (Polynomial.mem_roots rne).2 this
    have hZcard : Z.card ≤ (p : ℚ[X]).natDegree := by
      have himg : (Z.image α).card ≤ ((p : ℚ[X]).roots.toFinset).card := by
        have : Z.image α ⊆ (p : ℚ[X]).roots.toFinset := by
          intro x hx
          have : x ∈ (p : ℚ[X]).roots := hZroots (by simpa [Multiset.mem_coe] using hx)
          exact Multiset.mem_toFinset.2 this
        exact card_le_card this
      have hinjZ : (Z.image α).card = Z.card := card_image_of_injective _ hα
      have hrt : ((p : ℚ[X]).roots.toFinset).card ≤ (p : ℚ[X]).natDegree := by
        have h1 := Polynomial.card_roots' (p : ℚ[X])
        have h2 : ((p : ℚ[X]).roots.toFinset).card ≤ Multiset.card (p : ℚ[X]).roots :=
          Multiset.toFinset_card_le _
        omega
      omega
    have hsupp : coordSupport (ev p) = univ \ Z := by
      ext i
      simp [coordSupport, ev, evalCoords, Z, mem_sdiff, mem_filter]
    have hcard : (coordSupport (ev p)).card = k - Z.card := by
      rw [hsupp, Finset.card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have : Z.card ≤ k - ℓ - 1 := by
      have : (p : ℚ[X]).natDegree ≤ k - ℓ - 1 := Nat.le_sub_one_of_lt hdeg'
      omega
    have : k - Z.card ≥ ℓ + 1 := by omega
    simpa [hcard] using this

lemma exists_exact_support {k ℓ : ℕ} {X : Submodule ℚ (Fin k → ℚ)}
    (hX : GoodSpace k ℓ X) (T : Finset (Fin k)) (hT : T.card = ℓ + 1) :
    ∃ x : Fin k → ℚ, x ∈ X ∧ coordSupport x = T := by
  let W : Submodule ℚ (Fin k → ℚ) :=
    { carrier := {x | ∀ i, i ∉ T → x i = 0}
      add_mem' := by
        intro a b ha hb i hi
        simp [ha i hi, hb i hi]
      zero_mem' := by intro i hi; simp
      smul_mem' := by
        intro c a ha i hi
        simp [ha i hi] }
  have hWdim : Module.finrank ℚ W = T.card := by
    let e : W →ₗ[ℚ] (T → ℚ) :=
      { toFun := fun x i => x.1 (i : Fin k)
        map_add' := fun _ _ => funext fun _ => rfl
        map_smul' := fun _ _ => funext fun _ => rfl }
    have hinj : Function.Injective e := by
      intro x y h
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ T
      · exact congrFun h ⟨i, hi⟩
      · have hx := x.2 i hi
        have hy := y.2 i hi
        simp [hx, hy]
    have hsurj : Function.Surjective e := by
      intro f
      let x : Fin k → ℚ := fun i => if hi : i ∈ T then f ⟨i, hi⟩ else 0
      have hx : x ∈ W := by
        intro i hi; simp [x, hi]
      refine ⟨⟨x, hx⟩, ?_⟩
      funext i
      simp [e, x, dif_pos i.property]
    have e' := LinearEquiv.ofBijective e ⟨hinj, hsurj⟩
    have : Module.finrank ℚ (T → ℚ) = T.card := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    exact (LinearEquiv.finrank_eq e').trans this
  have : FiniteDimensional ℚ (Fin k → ℚ) := inferInstance
  have : FiniteDimensional ℚ X := FiniteDimensional.finiteDimensional_submodule X
  have : FiniteDimensional ℚ W := FiniteDimensional.finiteDimensional_submodule W
  have hinf : 1 ≤ Module.finrank ℚ (X ⊓ W : Submodule ℚ (Fin k → ℚ)) := by
    have heq := Submodule.finrank_sup_add_finrank_inf_eq (K := ℚ) (V := Fin k → ℚ) X W
    have hsup : Module.finrank ℚ (X ⊔ W : Submodule ℚ (Fin k → ℚ)) ≤ k := by
      have := Submodule.finrank_le (X ⊔ W : Submodule ℚ (Fin k → ℚ))
      simpa [Module.finrank_fin_fun, Fintype.card_fin] using this
    have hXd : Module.finrank ℚ X = k - ℓ := hX.1
    have hsum0 : Module.finrank ℚ (X ⊔ W : Submodule ℚ (Fin k → ℚ)) +
          Module.finrank ℚ (X ⊓ W : Submodule ℚ (Fin k → ℚ)) =
        (k - ℓ) + T.card := by
      simpa [hXd, hWdim] using heq
    have hTle : T.card ≤ k := by
      have := Submodule.finrank_le W
      simpa [hWdim, Module.finrank_fin_fun, Fintype.card_fin] using this
    have hle : ℓ ≤ k := by
      have : ℓ + 1 ≤ k := by omega
      omega
    have hid : k - ℓ + T.card = k + 1 := by
      rw [hT]; omega
    have hsum : Module.finrank ℚ (X ⊔ W : Submodule ℚ (Fin k → ℚ)) +
          Module.finrank ℚ (X ⊓ W : Submodule ℚ (Fin k → ℚ)) = k + 1 := by
      rwa [hid] at hsum0
    omega
  have : Nontrivial (X ⊓ W : Submodule ℚ (Fin k → ℚ)) :=
    Module.nontrivial_of_finrank_pos (Nat.succ_le_iff.mp hinf)
  obtain ⟨x, hx0⟩ := exists_ne (0 : (X ⊓ W : Submodule ℚ (Fin k → ℚ)))
  have hxX : (x : Fin k → ℚ) ∈ X := (Submodule.mem_inf.mp x.property).1
  have hxW : (x : Fin k → ℚ) ∈ W := (Submodule.mem_inf.mp x.property).2
  have hx00 : (x : Fin k → ℚ) ≠ 0 := by
    intro hz
    apply hx0
    exact Subtype.ext hz
  have hsub : coordSupport (x : Fin k → ℚ) ⊆ T := by
    intro i hi
    by_contra hni
    have : (x : Fin k → ℚ) i = 0 := hxW i hni
    simp [coordSupport] at hi
    contradiction
  have hcard : ℓ + 1 ≤ (coordSupport (x : Fin k → ℚ)).card := hX.2 _ hxX hx00
  have : coordSupport (x : Fin k → ℚ) = T :=
    eq_of_subset_of_card_le hsub (by omega)
  exact ⟨x, hxX, this⟩


/-! ## Hypercube edges and the weak-saturation lower bound on `m` -/

def flipCoord {d : ℕ} (v : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  Function.update v i (! v i)

lemma flipCoord_involutive {d : ℕ} (v : Fin d → Bool) (i : Fin d) :
    flipCoord (flipCoord v i) i = v := by
  ext j
  by_cases h : j = i
  · subst h; simp [flipCoord]
  · simp [flipCoord, h]

lemma flipCoord_ne {d : ℕ} (v : Fin d → Bool) (i : Fin d) :
    flipCoord v i ≠ v := by
  intro h
  have := congrFun h i
  simp [flipCoord] at this

lemma flipCoord_injective {d : ℕ} (v : Fin d → Bool) :
    Function.Injective (fun i : Fin d => flipCoord v i) := by
  intro i j h
  have hi := congrFun h i
  by_cases hij : i = j
  · exact hij
  · have : (! v i) = v i := by
      simpa [flipCoord, hij] using hi
    simp at this

def dirEdge {d : ℕ} (v : Fin d → Bool) (i : Fin d) : Sym2 (Fin d → Bool) :=
  s(v, flipCoord v i)

lemma dirEdge_comm {d : ℕ} (v : Fin d → Bool) (i : Fin d) :
    dirEdge (flipCoord v i) i = dirEdge v i := by
  simp [dirEdge, Sym2.eq_swap, flipCoord_involutive]

lemma adj_flipCoord {d : ℕ} (v : Fin d → Bool) (i : Fin d) :
    (hypercube d).Adj v (flipCoord v i) := by
  rw [hypercube, SimpleGraph.fromRel_adj]
  refine ⟨(flipCoord_ne v i).symm, Or.inl ⟨i, ?_, ?_⟩⟩
  · simp [flipCoord]
  · intro j hj
    simp [flipCoord, hj]

lemma dirEdge_mem {d : ℕ} (v : Fin d → Bool) (i : Fin d) :
    dirEdge v i ∈ (hypercube d).edgeSet :=
  (SimpleGraph.mem_edgeSet (G := hypercube d)).mpr (adj_flipCoord v i)

lemma degree_hypercube {d : ℕ} (v : Fin d → Bool) :
    (hypercube d).degree v = d := by
  -- SimpleGraph.degree is ncard of neighborSet or Finset.card of neighborFinset
  change ((hypercube d).neighborFinset v).card = d
  -- prove neighborFinset = image of flipCoord
  have hset : (hypercube d).neighborSet v = Set.range (fun i : Fin d => flipCoord v i) := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, Set.mem_range]
    constructor
    · intro hadj
      have hne : v ≠ w := hadj.ne
      have : DiffOne (d := d) v w ∨ DiffOne (d := d) w v := by
        simpa [hypercube, SimpleGraph.fromRel_adj, hne] using hadj
      rcases this with ⟨i, hiv, hrest⟩ | ⟨i, hiw, hrest⟩
      · refine ⟨i, ?_⟩
        ext j
        by_cases hj : j = i
        · subst hj; simp [flipCoord]; exact Bool.eq_not_iff.mpr hiv
        · simp [flipCoord, hj, hrest j hj]
      · refine ⟨i, ?_⟩
        ext j
        by_cases hj : j = i
        · subst hj; simp [flipCoord]; exact Bool.eq_not_iff.mpr hiw.symm
        · simp [flipCoord, hj, (hrest j hj).symm]
    · intro h
      obtain ⟨i, rfl⟩ := h
      exact adj_flipCoord v i
  have hfin : (hypercube d).neighborFinset v =
      Finset.univ.image (fun i : Fin d => flipCoord v i) := by
    ext w
    constructor
    · intro hw
      have hadj : (hypercube d).Adj v w := by
        simpa [SimpleGraph.mem_neighborFinset] using hw
      have : w ∈ (hypercube d).neighborSet v := by
        simpa [SimpleGraph.mem_neighborSet] using hadj
      rw [hset] at this
      obtain ⟨i, rfl⟩ := this
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    · intro hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      have : flipCoord v i ∈ (hypercube d).neighborSet v := by
        rw [hset]; exact ⟨i, rfl⟩
      have hadj : (hypercube d).Adj v (flipCoord v i) := by
        simpa [SimpleGraph.mem_neighborSet] using this
      simpa [SimpleGraph.mem_neighborFinset] using hadj
  rw [hfin, Finset.card_image_of_injective _ (flipCoord_injective v), card_univ,
    Fintype.card_fin]

/- Percolation monotonicity -/

lemma infectStep_subset {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    A ⊆ infectStep G r A := by
  intro v hv; exact Or.inl hv

lemma mem_infectStep {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) (A : Set V) (v : V) :
    v ∈ infectStep G r A ↔ v ∈ A ∨ r ≤ (G.neighborSet v ∩ A).ncard := by
  simp [infectStep]

lemma infectIter_zero {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    infectIter G r A 0 = A := rfl

lemma infectIter_succ {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) (A : Set V) (n : ℕ) :
    infectIter G r A (n + 1) = infectStep G r (infectIter G r A n) := rfl

lemma infectIter_mono_succ {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) (A : Set V) (n : ℕ) :
    infectIter G r A n ⊆ infectIter G r A (n + 1) := by
  rw [infectIter_succ]
  exact infectStep_subset G r _

lemma infectIter_mono {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) (A : Set V) {m n : ℕ}
    (hmn : m ≤ n) : infectIter G r A m ⊆ infectIter G r A n := by
  induction n, hmn using Nat.le_induction with
  | base => exact fun _ hx => hx
  | succ n _ ih => exact fun v hv => infectIter_mono_succ G r A n (ih hv)


/-! ## Weak saturation of stars and the inequality `m ≥ wsat / r` -/

lemma infectStep_mono_set {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    {A B : Set V} (h : A ⊆ B) : infectStep G r A ⊆ infectStep G r B := by
  intro v hv
  rw [mem_infectStep] at hv ⊢
  rcases hv with hA | hdeg
  · exact Or.inl (h hA)
  · refine Or.inr (le_trans hdeg ?_)
    exact Set.ncard_le_ncard (Set.inter_subset_inter_right _ h)
      (Set.toFinite _)

lemma infectIter_mono_set {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    {A B : Set V} (h : A ⊆ B) (n : ℕ) :
    infectIter G r A n ⊆ infectIter G r B n := by
  induction n with
  | zero => simpa [infectIter_zero] using h
  | succ n ih =>
    rw [infectIter_succ, infectIter_succ]
    exact infectStep_mono_set G r ih

lemma Percolates.mono {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    {A B : Set V} (h : A ⊆ B) (hp : Percolates G r A) : Percolates G r B := by
  intro v
  obtain ⟨n, hv⟩ := hp v
  exact ⟨n, infectIter_mono_set G r h n hv⟩

lemma percolates_univ {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    Percolates G r (Set.univ : Set V) := by
  intro v
  exact ⟨0, by simp [infectIter_zero]⟩

/-- `e` completes a copy of the star `S_{r+1}` relative to the already-present
edges `E`: some endpoint of `e` already has at least `r` incident edges in `E`. -/
def CompletesStar {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (E : Set (Sym2 V)) (e : Sym2 V) : Prop :=
  ∃ v : V, e ∈ G.incidenceSet v ∧ r ≤ (G.incidenceSet v ∩ E).ncard

/-- `F` is a weakly `(G, S_{r+1})`-saturated spanning subgraph, recorded by its
edge set. -/
def WeaklyStarSaturated {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (F : Set (Sym2 V)) : Prop :=
  F ⊆ G.edgeSet ∧
    ∃ (n : ℕ) (es : Fin n → Sym2 V),
      Function.Injective es ∧
        (∀ i, es i ∈ G.edgeSet \ F) ∧
          (∀ e ∈ G.edgeSet, e ∈ F ∨ ∃ i, es i = e) ∧
            ∀ i : Fin n,
              CompletesStar G r (F ∪ es '' {j : Fin n | j < i}) (es i)

noncomputable def wsat {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) : ℕ :=
  sInf {k | ∃ F : Set (Sym2 V), F.ncard = k ∧ WeaklyStarSaturated G r F}

lemma firstTime_spec {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    {A : Set V} (hp : Percolates G r A) (v : V) :
    v ∈ infectIter G r A (Nat.find (hp v)) :=
  Nat.find_spec (hp v)

lemma firstTime_le_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    {A : Set V} (hp : Percolates G r A) (v : V) (n : ℕ) :
    Nat.find (hp v) ≤ n ↔ v ∈ infectIter G r A n := by
  constructor
  · intro h
    exact infectIter_mono G r A h (Nat.find_spec (hp v))
  · intro hv
    exact Nat.find_min' (hp v) hv

lemma firstTime_of_not_initial {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    {A : Set V} (hp : Percolates G r A) {v : V} (hvA : v ∉ A) :
    0 < Nat.find (hp v) := by
  have : v ∉ infectIter G r A 0 := by
    simpa [infectIter_zero] using hvA
  exact Nat.pos_of_ne_zero (fun hz => this ((firstTime_le_iff hp v 0).mp (by simp [hz])))

lemma enters_with_r_neighbors {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    {A : Set V} (hp : Percolates G r A) {v : V} (hvA : v ∉ A) :
    r ≤ (G.neighborSet v ∩
      {w | Nat.find (hp w) < Nat.find (hp v)}).ncard := by
  have hpos : 0 < Nat.find (hp v) := by
    have : v ∉ infectIter G r A 0 := by simpa [infectIter_zero] using hvA
    exact Nat.pos_of_ne_zero (fun hz => this (by
      have := firstTime_le_iff hp v 0
      simpa [hz, infectIter_zero] using this.mp (by simp [hz])))
  set n := Nat.find (hp v) - 1
  have hn : Nat.find (hp v) = n + 1 := (Nat.sub_add_cancel hpos).symm
  have hv : v ∈ infectIter G r A (n + 1) := by
    rw [← hn]; exact Nat.find_spec (hp v)
  have hvn : v ∉ infectIter G r A n := by
    intro hmem
    have : Nat.find (hp v) ≤ n := (firstTime_le_iff hp v n).mpr hmem
    omega
  have : v ∈ infectStep G r (infectIter G r A n) := by
    rwa [← infectIter_succ]
  have hdeg : r ≤ (G.neighborSet v ∩ infectIter G r A n).ncard := by
    have := (mem_infectStep G r (infectIter G r A n) v).mp this
    exact this.resolve_left hvn
  refine le_trans hdeg (Set.ncard_le_ncard ?_ (Set.toFinite _))
  intro w hw
  have : w ∈ infectIter G r A n := hw.2
  have hwle : Nat.find (hp w) ≤ n := (firstTime_le_iff hp w n).mpr this
  have hlt : Nat.find (hp w) < Nat.find (hp v) := by
    rw [hn]; exact Nat.lt_succ_of_le hwle
  exact ⟨hw.1, hlt⟩

lemma le_m {V : Type*} [Fintype V] (G : SimpleGraph V) (r b : ℕ)
    (h : ∀ A : Set V, Percolates G r A → b ≤ A.ncard) : b ≤ m G r := by
  have hs : {k | ∃ A : Set V, A.ncard = k ∧ Percolates G r A}.Nonempty := by
    refine ⟨(Set.univ : Set V).ncard, ?_⟩
    exact ⟨Set.univ, rfl, percolates_univ G r⟩
  refine (le_csInf hs ?_)
  intro k hk
  obtain ⟨A, rfl, hp⟩ := hk
  exact h A hp


/-! ## Seed subgraphs and the inequality ingredients for Lemma 2.1 -/

open SimpleGraph

/-- Degree of `v` in the spanning subgraph with edge set `F`. -/
def degIn {V : Type*} [Fintype V] (G : SimpleGraph V) (F : Set (Sym2 V)) (v : V) : ℕ :=
  (G.incidenceSet v ∩ F).ncard

/-- Vertices that already have enough incident edges in `F` to start or complete a star. -/
def AF {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) (F : Set (Sym2 V)) : Set V :=
  {v | min r (G.degree v) ≤ degIn G F v}

lemma ncard_incidenceSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    (G.incidenceSet v).ncard = G.degree v := by
  rw [← card_incidenceFinset_eq_degree (G := G) (v := v), ← Set.ncard_coe_finset,
    coe_incidenceFinset]

lemma degIn_le_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (F : Set (Sym2 V)) (v : V) :
    degIn G F v ≤ G.degree v := by
  have : G.incidenceSet v ∩ F ⊆ G.incidenceSet v := Set.inter_subset_left
  rw [degIn, ← ncard_incidenceSet G v]
  exact Set.ncard_le_ncard this (Set.toFinite _)

lemma incidence_subset_of_degIn_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (F : Set (Sym2 V)) (v : V)
    (h : G.degree v ≤ degIn G F v) :
    G.incidenceSet v ⊆ F := by
  have hsub : G.incidenceSet v ∩ F ⊆ G.incidenceSet v := Set.inter_subset_left
  have hn : (G.incidenceSet v ∩ F).ncard = (G.incidenceSet v).ncard := by
    apply le_antisymm
    · exact Set.ncard_le_ncard hsub (Set.toFinite _)
    · rw [ncard_incidenceSet G v]
      exact h
  have heq : G.incidenceSet v ∩ F = G.incidenceSet v :=
    Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
  intro e he
  exact (heq.symm ▸ he).2

lemma degIn_lt_of_missing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (F : Set (Sym2 V)) {v : V} {e : Sym2 V}
    (he : e ∈ G.incidenceSet v) (hne : e ∉ F) :
    degIn G F v < G.degree v := by
  by_contra h
  have : G.incidenceSet v ⊆ F := incidence_subset_of_degIn_eq G F v (Nat.not_lt.mp h)
  exact hne (this he)

lemma AF_degIn_ge_r_of_missing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (F : Set (Sym2 V)) {v : V} {e : Sym2 V}
    (hv : v ∈ AF G r F) (he : e ∈ G.incidenceSet v) (hne : e ∉ F) :
    r ≤ degIn G F v := by
  have hlt := degIn_lt_of_missing G F he hne
  have : min r (G.degree v) ≤ degIn G F v := hv
  have : min r (G.degree v) = r := by
    have : r ≤ G.degree v := by
      have := degIn_le_degree G F v
      omega
    exact min_eq_left this
  omega

noncomputable def edgeKey {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ} {A : Set V}
    (hp : Percolates G r A) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun v w => min (Nat.find (hp v)) (Nat.find (hp w)), by
    intro a b; exact min_comm _ _⟩

lemma edgeKey_mk {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ} {A : Set V}
    (hp : Percolates G r A) (v w : V) :
    edgeKey hp s(v, w) = min (Nat.find (hp v)) (Nat.find (hp w)) :=
  rfl

lemma exists_min_endpoint {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ} {A : Set V}
    (hp : Percolates G r A) (e : Sym2 V) :
    ∃ v : V, v ∈ e ∧ Nat.find (hp v) = edgeKey hp e := by
  refine Sym2.ind (fun v w => ?_) e
  rcases le_total (Nat.find (hp v)) (Nat.find (hp w)) with h | h
  · refine ⟨v, Sym2.mem_mk_left _ _, ?_⟩
    simp [edgeKey_mk, min_eq_left h]
  · refine ⟨w, Sym2.mem_mk_right _ _, ?_⟩
    simp [edgeKey_mk, min_eq_right h]

lemma exists_chosenAt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (v : V) :
    ∃ S : Finset (Sym2 V), S ⊆ G.incidenceFinset v ∧ S.card = min r (G.degree v) :=
  Finset.exists_subset_card_eq (by
    rw [card_incidenceFinset_eq_degree]
    exact min_le_right _ _)

noncomputable def chosenAt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (v : V) : Finset (Sym2 V) :=
  Classical.choose (exists_chosenAt G r v)

lemma chosenAt_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (v : V) :
    chosenAt G r v ⊆ G.incidenceFinset v :=
  (Classical.choose_spec (exists_chosenAt G r v)).1

lemma chosenAt_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (v : V) :
    (chosenAt G r v).card = min r (G.degree v) :=
  (Classical.choose_spec (exists_chosenAt G r v)).2

noncomputable def seedFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (A : Set V) : Finset (Sym2 V) :=
  A.toFinset.biUnion (fun v => chosenAt G r v)

lemma seedFinset_subset_edgeSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    (seedFinset G r A : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  obtain ⟨v, hvA, heS⟩ := Finset.mem_biUnion.mp (show e ∈ seedFinset G r A from he)
  exact incidenceSet_subset G v
    ((mem_incidenceFinset G v e).mp (chosenAt_subset G r v heS))

lemma seedFinset_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    (seedFinset G r A).card ≤ r * A.ncard := by
  have hsum : (seedFinset G r A).card ≤ ∑ v ∈ A.toFinset, (chosenAt G r v).card :=
    card_biUnion_le
  have hterm : ∀ v ∈ A.toFinset, (chosenAt G r v).card ≤ r := by
    intro v _
    rw [chosenAt_card]
    exact min_le_left _ _
  have hsumr : ∑ v ∈ A.toFinset, (chosenAt G r v).card ≤ A.toFinset.card * r := by
    have := Finset.sum_le_sum hterm
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using this
  have hA : A.toFinset.card = A.ncard := (Set.ncard_eq_toFinset_card' A).symm
  calc
    (seedFinset G r A).card ≤ ∑ v ∈ A.toFinset, (chosenAt G r v).card := hsum
    _ ≤ A.toFinset.card * r := hsumr
    _ = r * A.ncard := by rw [hA, mul_comm]

lemma subset_AF_of_seed {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    A ⊆ AF G r (seedFinset G r A) := by
  intro v hvA
  have hsub : (chosenAt G r v : Set (Sym2 V)) ⊆
      G.incidenceSet v ∩ (seedFinset G r A : Set (Sym2 V)) := by
    intro e he
    constructor
    · exact (mem_incidenceFinset G v e).mp (chosenAt_subset G r v he)
    · exact Finset.mem_biUnion.mpr ⟨v, Set.mem_toFinset.mpr hvA, he⟩
  have hle : (chosenAt G r v).card ≤ degIn G (seedFinset G r A) v := by
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    simpa [degIn, Set.ncard_coe_finset] using this
  have : min r (G.degree v) ≤ degIn G (seedFinset G r A) v := by
    rwa [chosenAt_card] at hle
  exact this

lemma wsat_le_ncard {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    {F : Set (Sym2 V)} (h : WeaklyStarSaturated G r F) :
    wsat G r ≤ F.ncard :=
  Nat.sInf_le ⟨F, rfl, h⟩


lemma pairwise_key_get {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ} {A : Set V}
    (hp : Percolates G r A) {l : List (Sym2 V)}
    (h : List.Pairwise (fun a b => edgeKey hp a ≤ edgeKey hp b) l)
    {i j : Fin l.length} (hij : i ≤ j) :
    edgeKey hp (l.get i) ≤ edgeKey hp (l.get j) := by
  rcases eq_or_lt_of_le hij with h_eq | hlt
  · subst h_eq; exact le_rfl
  · exact (List.pairwise_iff_get.mp h) i j hlt

/-- If the seed `A_F` percolates, then `F` is weakly `(G, S_{r+1})`-saturated. -/
lemma weakly_star_saturated_of_AF_percolates {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) {F : Set (Sym2 V)}
    (hFsub : F ⊆ G.edgeSet) (hp : Percolates G r (AF G r F)) :
    WeaklyStarSaturated G r F := by
  let S : Finset (Sym2 V) := (G.edgeSet \ F).toFinset
  let l := S.toList.mergeSort (fun a b => edgeKey hp a ≤ edgeKey hp b)
  have hperm : l.Perm S.toList := List.mergeSort_perm _ _
  have hnodup : l.Nodup := (List.Perm.nodup_iff hperm).2 S.nodup_toList
  have hmem : ∀ e, e ∈ l ↔ e ∈ S := by
    intro e
    rw [hperm.mem_iff, Finset.mem_toList]
  haveI : IsTrans (Sym2 V) (fun a b => edgeKey hp a ≤ edgeKey hp b) :=
    ⟨fun _ _ _ h₁ h₂ => le_trans h₁ h₂⟩
  haveI : Std.Total (fun a b => edgeKey hp a ≤ edgeKey hp b) :=
    ⟨fun a b => le_total (edgeKey hp a) (edgeKey hp b)⟩
  have hpair : List.Pairwise (fun a b => edgeKey hp a ≤ edgeKey hp b) l :=
    List.pairwise_mergeSort' (fun a b => edgeKey hp a ≤ edgeKey hp b) S.toList
  let n := l.length
  let es : Fin n → Sym2 V := fun i => l.get i
  have hinj : Function.Injective es := by
    intro i j hij
    exact (List.nodup_iff_injective_get.mp hnodup) hij
  have hesF : ∀ i, es i ∈ G.edgeSet \ F := by
    intro i
    have : es i ∈ S := (hmem _).1 (List.get_mem l i)
    simpa [S, Set.mem_toFinset] using this
  have hcover : ∀ e ∈ G.edgeSet, e ∈ F ∨ ∃ i, es i = e := by
    intro e he
    by_cases hFe : e ∈ F
    · exact Or.inl hFe
    · have hS : e ∈ S := by simp [S, Set.mem_toFinset, he, hFe]
      have hl : e ∈ l := (hmem e).2 hS
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hl
      exact Or.inr ⟨i, hi⟩
  refine ⟨hFsub, n, es, hinj, hesF, hcover, ?_⟩
  intro i
  obtain ⟨v, hvmem, hvkey⟩ := exists_min_endpoint hp (es i)
  have hsd : es i ∈ G.edgeSet ∧ es i ∉ F := by
    simpa [Set.mem_sdiff] using hesF i
  have heE : es i ∈ G.edgeSet := hsd.1
  have heF : es i ∉ F := hsd.2
  have hinc : es i ∈ G.incidenceSet v := ⟨heE, hvmem⟩
  let Eprev : Set (Sym2 V) := F ∪ es '' {j : Fin n | (j : ℕ) < i}
  have hFprev : F ⊆ Eprev := Set.subset_union_left
  by_cases hvAF : v ∈ AF G r F
  · refine ⟨v, hinc, ?_⟩
    have hr0 : r ≤ degIn G F v := AF_degIn_ge_r_of_missing G r F hvAF hinc heF
    have : G.incidenceSet v ∩ F ⊆ G.incidenceSet v ∩ Eprev :=
      Set.inter_subset_inter_right _ hFprev
    exact le_trans hr0 (Set.ncard_le_ncard this (Set.toFinite _))
  · refine ⟨v, hinc, ?_⟩
    let U := G.neighborSet v ∩ {w | Nat.find (hp w) < Nat.find (hp v)}
    have hU : r ≤ U.ncard := enters_with_r_neighbors hp hvAF
    have hinjW : Set.InjOn (fun w : V => (s(v, w) : Sym2 V)) U := by
      intro a ha b hb hab
      have hadj_a : G.Adj v a := (mem_neighborSet G v a).mp ha.1
      have : a = b ∨ (a = v ∧ b = v) := by
        have hiff := Sym2.eq_iff.mp hab
        rcases hiff with h | h
        · exact Or.inl h.2
        · exact Or.inr ⟨h.2, h.1.symm⟩
      rcases this with h | ⟨hav, hbv⟩
      · exact h
      · exact (hadj_a.ne (hav.symm ▸ rfl)).elim
    have hmap : (fun w : V => (s(v, w) : Sym2 V)) '' U ⊆ G.incidenceSet v ∩ Eprev := by
      intro e he
      obtain ⟨w, hwU, rfl⟩ := (Set.mem_image _ _ _).mp he
      have hadj : G.Adj v w := (mem_neighborSet G v w).mp hwU.1
      have hinc' : s(v, w) ∈ G.incidenceSet v := by
        simpa [mem_incidenceSet] using hadj
      have hkeylt : edgeKey hp s(v, w) < edgeKey hp (es i) := by
        rw [edgeKey_mk, ← hvkey]
        exact min_lt_iff.mpr (Or.inr hwU.2)
      have hcases : s(v, w) ∈ F ∨ s(v, w) ∈ es '' {j : Fin n | (j : ℕ) < i} := by
        by_cases hFe : s(v, w) ∈ F
        · exact Or.inl hFe
        · have hem : s(v, w) ∈ G.edgeSet := (mem_edgeSet (G := G)).mpr hadj
          have hS : s(v, w) ∈ S := by simp [S, Set.mem_toFinset, hem, hFe]
          have hl : s(v, w) ∈ l := (hmem _).2 hS
          obtain ⟨j, hj⟩ := List.mem_iff_get.mp hl
          have hjlt : (j : ℕ) < (i : ℕ) := by
            by_contra hnot
            have hle : (i : ℕ) ≤ j := Nat.not_lt.mp hnot
            have : edgeKey hp (es i) ≤ edgeKey hp (es ⟨j, j.isLt⟩) :=
              pairwise_key_get hp hpair hle
            have : edgeKey hp (es ⟨j, j.isLt⟩) = edgeKey hp s(v, w) := by
              have heq : es ⟨j, j.isLt⟩ = l.get j := by
                simp [es]
              rw [heq, hj]
            omega
          refine Or.inr ⟨⟨j, j.isLt⟩, hjlt, hj⟩
      exact ⟨hinc', hcases⟩
    have hcard : U.ncard = ((fun w : V => (s(v, w) : Sym2 V)) '' U).ncard :=
      (Set.InjOn.ncard_image hinjW).symm
    have hle : ((fun w : V => (s(v, w) : Sym2 V)) '' U).ncard ≤
        (G.incidenceSet v ∩ Eprev).ncard :=
      Set.ncard_le_ncard hmap (Set.toFinite _)
    exact le_trans hU (hcard ▸ hle)

lemma wsat_le_mul_of_percolates {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) {A : Set V} (hp : Percolates G r A) :
    wsat G r ≤ r * A.ncard := by
  let F : Set (Sym2 V) := seedFinset G r A
  have hF : F ⊆ G.edgeSet := seedFinset_subset_edgeSet G r A
  have hsub : A ⊆ AF G r F := subset_AF_of_seed G r A
  have hpAF : Percolates G r (AF G r F) := Percolates.mono hsub hp
  have hsat : WeaklyStarSaturated G r F :=
    weakly_star_saturated_of_AF_percolates G r hF hpAF
  have hcard : F.ncard ≤ r * A.ncard := by
    simpa [F, Set.ncard_coe_finset] using seedFinset_card_le G r A
  exact le_trans (wsat_le_ncard G r hsat) hcard

lemma m_ge_ceil_wsat_div {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (hr : 0 < r) :
    (wsat G r + (r - 1)) / r ≤ m G r := by
  refine le_m G r _ ?_
  intro A hp
  have hws : wsat G r ≤ r * A.ncard := wsat_le_mul_of_percolates G r hp
  have : wsat G r + (r - 1) ≤ A.ncard * r + (r - 1) := by
    have : wsat G r ≤ A.ncard * r := by rwa [mul_comm] at hws
    exact Nat.add_le_add_right this _
  exact (nat_div_le_iff_le_mul_add_pred hr).2 this


/-! ## Direct sums and coordinate projections for the inductive labelling -/

def inlVec {n m : ℕ} (v : Fin n → ℚ) : Fin (n + m) → ℚ :=
  fun i => if h : (i : ℕ) < n then v ⟨i, h⟩ else 0

def inrVec {n m : ℕ} (v : Fin m → ℚ) : Fin (n + m) → ℚ :=
  fun i => if h : n ≤ (i : ℕ) then v ⟨(i : ℕ) - n, Nat.sub_lt_left_of_lt_add h i.isLt⟩ else 0

lemma inlVec_add {n m} (v w : Fin n → ℚ) :
    inlVec (n := n) (m := m) (v + w) = inlVec v + inlVec w := by
  ext i; by_cases h : (i : ℕ) < n <;> simp [inlVec, h]

lemma inlVec_smul {n m} (a : ℚ) (v : Fin n → ℚ) :
    inlVec (n := n) (m := m) (a • v) = a • inlVec v := by
  ext i; by_cases h : (i : ℕ) < n <;> simp [inlVec, h]

lemma inrVec_add {n m} (v w : Fin m → ℚ) :
    inrVec (n := n) (m := m) (v + w) = inrVec v + inrVec w := by
  ext i; by_cases h : n ≤ (i : ℕ) <;> simp [inrVec, h]

lemma inrVec_smul {n m} (a : ℚ) (v : Fin m → ℚ) :
    inrVec (n := n) (m := m) (a • v) = a • inrVec v := by
  ext i; by_cases h : n ≤ (i : ℕ) <;> simp [inrVec, h]

lemma inlVec_zero {n m} : inlVec (n := n) (m := m) 0 = 0 := by
  ext i; by_cases h : (i : ℕ) < n <;> simp [inlVec, h]

lemma inrVec_zero {n m} : inrVec (n := n) (m := m) 0 = 0 := by
  ext i; by_cases h : n ≤ (i : ℕ) <;> simp [inrVec, h]

def predCoord {d : ℕ} (x : Fin (d + 1) → ℚ) : Fin d → ℚ :=
  fun i => x i.castSucc

def lastCoord {d : ℕ} (x : Fin (d + 1) → ℚ) : ℚ :=
  x (Fin.last d)

def restrictVert {d : ℕ} (v : Fin (d + 1) → Bool) : Fin d → Bool :=
  fun i => v i.castSucc

def extendVert {d : ℕ} (b : Bool) (v : Fin d → Bool) : Fin (d + 1) → Bool :=
  fun i => if h : (i : ℕ) < d then v ⟨i, h⟩ else b

lemma restrict_extend {d} (b : Bool) (v : Fin d → Bool) :
    restrictVert (extendVert b v) = v := by
  ext i
  simp [restrictVert, extendVert, i.isLt]

lemma extend_last {d} (b : Bool) (v : Fin d → Bool) :
    extendVert b v (Fin.last d) = b := by
  simp [extendVert, Fin.last]

def πCoord (d : ℕ) : (Fin (d + 1) → ℚ) →ₗ[ℚ] (Fin d → ℚ) where
  toFun := predCoord
  map_add' := by intro x y; ext i; simp [predCoord]
  map_smul' := by intro a x; ext i; simp [predCoord]

def Tz {d : ℕ} (z : Fin (d + 1) → ℚ) (hz : lastCoord z ≠ 0) :
    (Fin (d + 1) → ℚ) →ₗ[ℚ] (Fin (d + 1) → ℚ) where
  toFun x := x - (lastCoord x / lastCoord z) • z
  map_add' := by
    intro x y
    funext i
    simp only [lastCoord, Pi.add_apply, add_div, smul_eq_mul, Pi.sub_apply, Pi.smul_apply]
    ring
  map_smul' := by
    intro a x
    ext i
    simp [lastCoord, RingHom.id_apply]
    ring

lemma lastCoord_Tz {d} (z : Fin (d + 1) → ℚ) (hz : lastCoord z ≠ 0)
    (x : Fin (d + 1) → ℚ) : lastCoord (Tz z hz x) = 0 := by
  change lastCoord x - lastCoord x / lastCoord z * lastCoord z = 0
  have hz' : lastCoord z ≠ 0 := hz
  field_simp [hz']
  simp

lemma Tz_mem {d} {X : Submodule ℚ (Fin (d + 1) → ℚ)}
    {z x : Fin (d + 1) → ℚ} (hzX : z ∈ X) (hx : x ∈ X) (hz : lastCoord z ≠ 0) :
    Tz z hz x ∈ X := by
  have : Tz z hz x = x - (lastCoord x / lastCoord z) • z := rfl
  rw [this]
  exact X.sub_mem hx (X.smul_mem _ hzX)

structure EdgeLabelling (d r : ℕ) (X : Submodule ℚ (Fin d → ℚ)) where
  f : (Fin d → Bool) → Fin d → (Fin (w r d) → ℚ)
  consistent : ∀ v i, f v i = f (flipCoord v i) i
  Q2 : ∀ v, ∀ x, x ∈ X → ∑ i : Fin d, x i • f v i = 0
  Q3 : Submodule.span ℚ (Set.range fun p : (Fin d → Bool) × Fin d => f p.1 p.2) = ⊤


lemma exists_flip_of_adj {d : ℕ} {v w : Fin d → Bool}
    (h : (hypercube d).Adj v w) : ∃ i, w = flipCoord v i := by
  have hne : v ≠ w := h.ne
  have : DiffOne (d := d) v w ∨ DiffOne (d := d) w v := by
    simpa [hypercube, SimpleGraph.fromRel_adj, hne] using h
  rcases this with ⟨i, hiv, hrest⟩ | ⟨i, hiw, hrest⟩
  · refine ⟨i, ?_⟩
    ext j
    by_cases hj : j = i
    · subst hj
      simp [flipCoord]
      cases hv : v j <;> cases hw : w j <;> simp_all
    · simp [flipCoord, hj, hrest j hj]
  · refine ⟨i, ?_⟩
    ext j
    by_cases hj : j = i
    · subst hj
      simp [flipCoord]
      cases hv : v j <;> cases hw : w j <;> simp_all
    · simp [flipCoord, hj, (hrest j hj).symm]

lemma exists_dirEdge_of_mem {d : ℕ} {e : Sym2 (Fin d → Bool)}
    (he : e ∈ (hypercube d).edgeSet) :
    ∃ v i, e = dirEdge v i := by
  revert he
  refine Sym2.inductionOn e ?_
  intro v w he
  have hadj : (hypercube d).Adj v w :=
    (SimpleGraph.mem_edgeSet (G := hypercube d)).mp he
  obtain ⟨i, rfl⟩ := exists_flip_of_adj hadj
  exact ⟨v, i, rfl⟩

lemma dirEdge_mem_edgeFinset {d : ℕ} (v : Fin d → Bool) (i : Fin d) :
    dirEdge v i ∈ (hypercube d).edgeFinset :=
  (SimpleGraph.mem_edgeFinset (G := hypercube d)).mpr (dirEdge_mem v i)

lemma card_fun_bool (d : ℕ) : Fintype.card (Fin d → Bool) = 2 ^ d := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

lemma card_hypercube_edgeFinset (d : ℕ) :
    #((hypercube d).edgeFinset) = d * 2 ^ (d - 1) := by
  have hsum := (hypercube d).sum_degrees_eq_twice_card_edges
  have hdegs :
      ∑ v : Fin d → Bool, (hypercube d).degree v = ∑ _v : Fin d → Bool, d :=
    sum_congr rfl (fun v _ => degree_hypercube v)
  have hsumc : ∑ _v : Fin d → Bool, d = d * 2 ^ d := by
    rw [sum_const, card_univ]
    have : Fintype.card (Fin d → Bool) = 2 ^ d := card_fun_bool d
    rw [this, nsmul_eq_mul, Nat.cast_id, mul_comm]
  have h2 : 2 * #((hypercube d).edgeFinset) = d * 2 ^ d := by
    rw [← hsum, hdegs, hsumc]
  cases d with
  | zero =>
    simpa using h2
  | succ n =>
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by
      rw [Nat.pow_succ, mul_comm]
    have : #((hypercube (n + 1)).edgeFinset) = (n + 1) * 2 ^ n := by
      have h2' : 2 * #((hypercube (n + 1)).edgeFinset) = (n + 1) * (2 * 2 ^ n) := by
        simpa [hpow] using h2
      have hmul : 2 * #((hypercube (n + 1)).edgeFinset) = 2 * ((n + 1) * 2 ^ n) := by
        rw [h2']; ring
      exact Nat.mul_left_cancel (Nat.succ_pos 1) hmul
    simpa [Nat.succ_eq_add_one, Nat.add_sub_cancel] using this

lemma span_zero_eq_top_of_empty {n : ℕ} (hn : n = 0) :
    (⊤ : Submodule ℚ (Fin n → ℚ)) = ⊥ := by
  subst hn
  ext x
  constructor
  · intro
    have : x = 0 := Subsingleton.elim x 0
    simpa [this] using (Submodule.mem_bot (R := ℚ) (x := (0 : Fin 0 → ℚ)))
  · intro; exact Submodule.mem_top

def labelling_r_zero (d : ℕ) (X : Submodule ℚ (Fin d → ℚ)) :
    EdgeLabelling d 0 X where
  f := fun _ _ => 0
  consistent := fun _ _ => rfl
  Q2 := by
    intro v x hx
    simp
  Q3 := by
    have hspan :
        Submodule.span ℚ
          (Set.range fun _ : (Fin d → Bool) × Fin d => (0 : Fin (w 0 d) → ℚ)) = ⊥ := by
      apply Submodule.span_eq_bot.mpr
      intro x hx
      obtain ⟨_, rfl⟩ := hx
      rfl
    rw [hspan, show w 0 d = 0 from w_zero_left d]
    exact (span_zero_eq_top_of_empty rfl).symm

lemma labelling_r_eq {d : ℕ} (X : Submodule ℚ (Fin d → ℚ))
    (hX : GoodSpace d d X) : Nonempty (EdgeLabelling d d X) := by
  let E := (hypercube d).edgeFinset
  have hcard : E.card = w d d :=
    (card_hypercube_edgeFinset d).trans (w_eq_when_eq d).symm
  have eE : E ≃ Fin (w d d) := by
    have : Fintype.card ↥E = w d d := by
      rw [Fintype.card_coe, hcard]
    exact Fintype.equivFinOfCardEq this
  have hXbot : X = ⊥ := by
    have hdim : Module.finrank ℚ X = 0 := by
      simpa [Nat.sub_self] using hX.1
    exact Submodule.finrank_eq_zero.mp hdim
  refine ⟨{
    f := fun v i => Pi.single (eE ⟨dirEdge v i, dirEdge_mem_edgeFinset v i⟩) (1 : ℚ)
    consistent := ?_
    Q2 := ?_
    Q3 := ?_ }⟩
  · intro v i
    have hsub : (⟨dirEdge v i, dirEdge_mem_edgeFinset v i⟩ : E) =
        ⟨dirEdge (flipCoord v i) i, dirEdge_mem_edgeFinset _ _⟩ :=
      Subtype.ext (dirEdge_comm v i).symm
    simp [hsub]
  · intro v x hx
    have : x = 0 := by
      rw [hXbot] at hx
      exact (Submodule.mem_bot (R := ℚ)).mp hx
    simp [this]
  · -- the standard basis is in the image, hence the span is ⊤
    have hbasis :
        (Set.range fun k : Fin (w d d) => Pi.single k (1 : ℚ)) ⊆
          Set.range fun p : (Fin d → Bool) × Fin d =>
            Pi.single (eE ⟨dirEdge p.1 p.2, dirEdge_mem_edgeFinset p.1 p.2⟩) (1 : ℚ) := by
      intro y hy
      obtain ⟨k, rfl⟩ := hy
      let e := eE.symm k
      obtain ⟨v, i, hv⟩ := exists_dirEdge_of_mem
        ((SimpleGraph.mem_edgeFinset (G := hypercube d)).mp e.property)
      refine ⟨(v, i), ?_⟩
      have : (⟨dirEdge v i, dirEdge_mem_edgeFinset v i⟩ : E) = e := by
        apply Subtype.ext
        simpa [hv]
      simp [this, e, Equiv.apply_symm_apply]
    have htop :
        Submodule.span ℚ
          (Set.range fun k : Fin (w d d) => Pi.basisFun ℚ (Fin (w d d)) k) = ⊤ :=
      (Pi.basisFun ℚ (Fin (w d d))).span_eq
    simp_rw [Pi.basisFun_apply] at htop
    exact eq_top_iff.mpr (htop.symm ▸ Submodule.span_mono hbasis)



def inlLM (n m : ℕ) : (Fin n → ℚ) →ₗ[ℚ] (Fin (n + m) → ℚ) where
  toFun := inlVec
  map_add' := inlVec_add
  map_smul' := by
    intro a x
    ext i
    exact congrFun (inlVec_smul (n := n) (m := m) a x) i

def inrLM (n m : ℕ) : (Fin m → ℚ) →ₗ[ℚ] (Fin (n + m) → ℚ) where
  toFun := inrVec
  map_add' := inrVec_add
  map_smul' := by
    intro a x
    ext i
    exact congrFun (inrVec_smul (n := n) (m := m) a x) i

def lastLM (d : ℕ) : (Fin (d + 1) → ℚ) →ₗ[ℚ] ℚ where
  toFun := lastCoord
  map_add' := by intro x y; simp [lastCoord]
  map_smul' := by intro a x; simp [lastCoord, RingHom.id_apply]

lemma eq_castSucc_or_last {d : ℕ} (i : Fin (d + 1)) :
    (∃ j : Fin d, i = j.castSucc) ∨ i = Fin.last d := by
  by_cases h : (i : ℕ) < d
  · exact Or.inl ⟨⟨i, h⟩, Fin.ext rfl⟩
  · refine Or.inr (Fin.ext ?_)
    have hi : (i : ℕ) ≤ d := Nat.lt_succ_iff.mp i.isLt
    have hlast : ((Fin.last d) : ℕ) = d := Fin.val_last d
    omega

lemma predCoord_eq_zero_last {d : ℕ} {x : Fin (d + 1) → ℚ}
    (hp : predCoord x = 0) :
    coordSupport x ⊆ {Fin.last d} := by
  intro i hi
  have hne : x i ≠ 0 := (mem_filter.mp hi).2
  rcases eq_castSucc_or_last i with ⟨j, rfl⟩ | rfl
  · have : predCoord x j = 0 := congrFun hp j
    exact (hne this).elim
  · simp

lemma mem_ker_π {d : ℕ} {x : Fin (d + 1) → ℚ} :
    x ∈ LinearMap.ker (πCoord d) ↔ predCoord x = 0 :=
  LinearMap.mem_ker

lemma goodSpace_inf_ker_π {d r : ℕ} {X : Submodule ℚ (Fin (d + 1) → ℚ)}
    (hX : GoodSpace (d + 1) r X) (hr : 0 < r) :
    X ⊓ LinearMap.ker (πCoord d) = ⊥ := by
  ext x
  constructor
  · intro hx
    have hxX : x ∈ X := hx.1
    have hp : predCoord x = 0 := mem_ker_π.mp hx.2
    by_contra hne
    have hne' : x ≠ 0 := by
      intro h
      apply hne
      subst h
      exact Submodule.zero_mem _
    have hcard := hX.2 x hxX hne'
    have hsub : coordSupport x ⊆ {Fin.last d} := predCoord_eq_zero_last hp
    have : (coordSupport x).card ≤ 1 := (card_le_card hsub).trans (by simp)
    omega
  · intro hx
    have : x = 0 := (Submodule.mem_bot (R := ℚ)).mp hx
    subst this
    exact ⟨X.zero_mem, Submodule.zero_mem _⟩

lemma π_inj_on_last_zero {d : ℕ} {x y : Fin (d + 1) → ℚ}
    (hx : lastCoord x = 0) (hy : lastCoord y = 0)
    (h : predCoord x = predCoord y) : x = y := by
  ext i
  rcases eq_castSucc_or_last i with ⟨j, rfl⟩ | rfl
  · exact congrFun h j
  · change lastCoord x = lastCoord y
    simp [hx, hy]

lemma coordSupport_predCoord {d : ℕ} (x : Fin (d + 1) → ℚ) :
    (coordSupport (predCoord x)).image Fin.castSucc = coordSupport x \ {Fin.last d} := by
  ext j
  constructor
  · intro hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    have hne : predCoord x i ≠ 0 := (mem_filter.mp hi).2
    have hmem : i.castSucc ∈ coordSupport x := by
      simpa [coordSupport, predCoord] using hne
    have hne_last : i.castSucc ≠ Fin.last d := by
      intro h
      have : (i : ℕ) = d := by
        simpa [Fin.val_last, Fin.coe_castSucc] using congrArg Fin.val h
      exact (Nat.ne_of_lt i.isLt) this
    exact mem_sdiff.mpr ⟨hmem, by simp [hne_last]⟩
  · intro hj
    have hmem := (mem_sdiff.mp hj).1
    have hnot := (mem_sdiff.mp hj).2
    have hne : x j ≠ 0 := (mem_filter.mp hmem).2
    rcases eq_castSucc_or_last j with ⟨i, rfl⟩ | rfl
    · refine mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hne⟩, rfl⟩
    · exact (hnot (mem_singleton_self _)).elim

lemma card_coordSupport_predCoord {d : ℕ} (x : Fin (d + 1) → ℚ) :
    (coordSupport (predCoord x)).card = (coordSupport x \ {Fin.last d}).card := by
  rw [← coordSupport_predCoord, card_image_of_injective _ (Fin.castSucc_injective _)]

lemma card_sdiff_last_ge {d : ℕ} (x : Fin (d + 1) → ℚ) :
    (coordSupport x).card - 1 ≤ (coordSupport x \ {Fin.last d}).card := by
  by_cases hlast : Fin.last d ∈ coordSupport x
  · have : {Fin.last d} ∩ coordSupport x = {Fin.last d} :=
      singleton_inter_of_mem hlast
    rw [card_sdiff, this, card_singleton]
  · have hdis : Disjoint (coordSupport x) {Fin.last d} := by
      simp [disjoint_singleton_right, hlast]
    have : coordSupport x \ {Fin.last d} = coordSupport x :=
      sdiff_eq_self_iff_disjoint.mpr hdis
    rw [this]
    exact Nat.sub_le _ _

lemma finrank_map_π {d r : ℕ} {X : Submodule ℚ (Fin (d + 1) → ℚ)}
    (hX : GoodSpace (d + 1) r X) (hr : 0 < r) :
    Module.finrank ℚ (X.map (πCoord d)) = Module.finrank ℚ X := by
  have hinj : Function.Injective ((πCoord d).domRestrict X) := by
    intro x y h
    apply Subtype.ext
    have : (πCoord d) (x.1 - y.1) = 0 := by
      have : (πCoord d) x.1 = (πCoord d) y.1 := h
      simp [this]
    have hker : (x.1 - y.1) ∈ LinearMap.ker (πCoord d) := LinearMap.mem_ker.mpr this
    have hxX : (x.1 - y.1) ∈ X := X.sub_mem x.2 y.2
    have hin : (x.1 - y.1) ∈ X ⊓ LinearMap.ker (πCoord d) := ⟨hxX, hker⟩
    rw [goodSpace_inf_ker_π hX hr] at hin
    exact sub_eq_zero.mp ((Submodule.mem_bot (R := ℚ)).mp hin)
  have hrange :
      LinearMap.range ((πCoord d).domRestrict X) = X.map (πCoord d) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hy
      exact Submodule.mem_map.mpr ⟨x.1, x.2, hx⟩
    · intro hy
      obtain ⟨w, hw, hπ⟩ := Submodule.mem_map.mp hy
      exact LinearMap.mem_range.mpr ⟨⟨w, hw⟩, hπ⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hinj]

lemma goodSpace_X1 {d r : ℕ} {X : Submodule ℚ (Fin (d + 1) → ℚ)}
    (hX : GoodSpace (d + 1) r X) (hr : 0 < r) :
    GoodSpace d (r - 1) (X.map (πCoord d)) := by
  constructor
  · have hdim := finrank_map_π hX hr
    have hid : d + 1 - r = d - (r - 1) := by omega
    rw [hdim, hX.1, hid]
  · intro y hy hy0
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    have hx0 : x ≠ 0 := by
      intro h
      apply hy0
      subst h
      ext i
      simp [πCoord, predCoord]
    have hcard := hX.2 x hx hx0
    have : (r - 1) + 1 ≤ (coordSupport (predCoord x)).card := by
      rw [card_coordSupport_predCoord]
      have hge := card_sdiff_last_ge x
      have : (coordSupport x).card - 1 ≥ r := by omega
      omega
    simpa [πCoord] using this

lemma image_Tz {d : ℕ} {X : Submodule ℚ (Fin (d + 1) → ℚ)}
    {z : Fin (d + 1) → ℚ} (hzX : z ∈ X) (hz : lastCoord z ≠ 0) :
    X.map (Tz z hz) = X ⊓ LinearMap.ker (lastLM d) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    refine ⟨Tz_mem hzX hy hz, ?_⟩
    exact LinearMap.mem_ker.mpr (lastCoord_Tz z hz y)
  · intro hx
    have hlast : lastCoord x = 0 := LinearMap.mem_ker.mp hx.2
    have hTz : Tz z hz x = x := by
      have hzdiv : lastCoord x / lastCoord z = 0 := by simp [hlast]
      simp [Tz, hzdiv]
    refine ⟨x, hx.1, hTz⟩

lemma finrank_last_zero {d : ℕ} {X : Submodule ℚ (Fin (d + 1) → ℚ)}
    {z : Fin (d + 1) → ℚ} (hzX : z ∈ X) (hz : lastCoord z ≠ 0) :
    Module.finrank ℚ
        (X ⊓ LinearMap.ker (lastLM d) : Submodule ℚ (Fin (d + 1) → ℚ)) =
      Module.finrank ℚ X - 1 := by
  let f : X →ₗ[ℚ] ℚ := (lastLM d).domRestrict X
  have hf0 : f ≠ 0 := by
    intro hf
    refine hz ?_
    change lastLM d z = 0
    have : f ⟨z, hzX⟩ = 0 := by rw [hf]; simp
    exact this
  have hrange_ne : LinearMap.range f ≠ ⊥ := fun h => hf0 (LinearMap.range_eq_bot.mp h)
  have hr1 : Module.finrank ℚ (LinearMap.range f) = 1 := by
    have hle := Submodule.finrank_le (LinearMap.range f)
    have : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
    have hle1 : Module.finrank ℚ (LinearMap.range f) ≤ 1 := by simpa [this] using hle
    have hne0 : Module.finrank ℚ (LinearMap.range f) ≠ 0 := by
      intro h0
      exact hrange_ne (Submodule.finrank_eq_zero.mp h0)
    omega
  have hadd := LinearMap.finrank_range_add_finrank_ker f
  have hkerdim : Module.finrank ℚ (LinearMap.ker f) = Module.finrank ℚ X - 1 := by
    omega
  let φ : LinearMap.ker f →ₗ[ℚ]
      (X ⊓ LinearMap.ker (lastLM d) : Submodule ℚ (Fin (d + 1) → ℚ)) :=
    { toFun := fun x =>
        ⟨x.1.1, ⟨x.1.2, LinearMap.mem_ker.mpr (by
          have hx : f x.1 = 0 := LinearMap.mem_ker.mp x.2
          simpa [f, lastLM, LinearMap.domRestrict_apply] using hx)⟩⟩
      map_add' := by intro a b; rfl
      map_smul' := by intro a b; rfl }
  have hinj : Function.Injective φ := by
    intro a b h
    refine Subtype.ext (Subtype.ext ?_)
    exact congrArg
      (fun t : ↥(X ⊓ LinearMap.ker (lastLM d) : Submodule ℚ (Fin (d + 1) → ℚ)) =>
        (t : Fin (d + 1) → ℚ)) h
  have hsurj : Function.Surjective φ := by
    intro y
    refine ⟨⟨⟨y.1, y.2.1⟩, ?_⟩, Subtype.ext rfl⟩
    exact LinearMap.mem_ker.mpr (by
      simpa [f, lastLM, LinearMap.domRestrict_apply] using LinearMap.mem_ker.mp y.2.2)
  have e := LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩
  rw [← LinearEquiv.finrank_eq e, hkerdim]

lemma finrank_map_eq_of_inj {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V]
    (f : V →ₗ[K] W) {p : Submodule K V} (hinj : Function.Injective (f.domRestrict p)) :
    Module.finrank K (p.map f) = Module.finrank K p := by
  have hrange : LinearMap.range (f.domRestrict p) = p.map f := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hy
      exact Submodule.mem_map.mpr ⟨x.1, x.2, hx⟩
    · intro hy
      obtain ⟨w, hw, hπ⟩ := Submodule.mem_map.mp hy
      exact LinearMap.mem_range.mpr ⟨⟨w, hw⟩, hπ⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hinj]

lemma goodSpace_X0 {d r : ℕ} {X : Submodule ℚ (Fin (d + 1) → ℚ)}
    (hX : GoodSpace (d + 1) r X) {z : Fin (d + 1) → ℚ}
    (hzX : z ∈ X) (hz : lastCoord z ≠ 0) :
    GoodSpace d r (X.map ((πCoord d).comp (Tz z hz))) := by
  have hmap : X.map ((πCoord d).comp (Tz z hz)) = (X.map (Tz z hz)).map (πCoord d) :=
    Submodule.map_comp (Tz z hz) (πCoord d) X
  rw [hmap]
  constructor
  · have hTz : Module.finrank ℚ (X.map (Tz z hz)) = Module.finrank ℚ X - 1 := by
      rw [image_Tz hzX hz, finrank_last_zero hzX hz]
    have hinj : Function.Injective ((πCoord d).domRestrict (X.map (Tz z hz))) := by
      intro x y hxy
      apply Subtype.ext
      have hxmem : x.1 ∈ X.map (Tz z hz) := x.property
      have hymem : y.1 ∈ X.map (Tz z hz) := y.property
      have hx' : x.1 ∈ X ⊓ LinearMap.ker (lastLM d) := by
        rwa [← image_Tz hzX hz]
      have hy' : y.1 ∈ X ⊓ LinearMap.ker (lastLM d) := by
        rwa [← image_Tz hzX hz]
      have hx0 : lastCoord x.1 = 0 := LinearMap.mem_ker.mp hx'.2
      have hy0 : lastCoord y.1 = 0 := LinearMap.mem_ker.mp hy'.2
      exact π_inj_on_last_zero hx0 hy0 hxy
    have : Module.finrank ℚ ((X.map (Tz z hz)).map (πCoord d)) =
        Module.finrank ℚ (X.map (Tz z hz)) :=
      finrank_map_eq_of_inj (πCoord d) hinj
    rw [this, hTz, hX.1]
    omega
  · intro y hy hy0
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    have hx0 : x ≠ 0 := by
      intro h
      apply hy0
      subst h
      ext i
      simp [πCoord, predCoord]
    have hx' : x ∈ X ⊓ LinearMap.ker (lastLM d) := by
      rwa [← image_Tz hzX hz]
    have hxX : x ∈ X := hx'.1
    have hlast0 : lastCoord x = 0 := LinearMap.mem_ker.mp hx'.2
    have hcard := hX.2 x hxX hx0
    have hnot : Fin.last d ∉ coordSupport x := by
      intro hmem
      have : x (Fin.last d) ≠ 0 := (mem_filter.mp hmem).2
      exact this hlast0
    have : coordSupport x \ {Fin.last d} = coordSupport x :=
      Finset.sdiff_eq_self_iff_disjoint.mpr (by simp [disjoint_singleton_right, hnot])
    have : (coordSupport (predCoord x)).card = (coordSupport x).card := by
      rw [card_coordSupport_predCoord, this]
    have : r + 1 ≤ (coordSupport (predCoord x)).card := by omega
    simpa [πCoord] using this


lemma restrict_flip_castSucc {d : ℕ} (v : Fin (d + 1) → Bool) (i : Fin d) :
    restrictVert (flipCoord v i.castSucc) = flipCoord (restrictVert v) i := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [restrictVert, flipCoord, Function.update]
  · simp [restrictVert, flipCoord, Function.update, hj,
      (Fin.castSucc_injective d).ne hj]

lemma restrict_flip_last {d : ℕ} (v : Fin (d + 1) → Bool) :
    restrictVert (flipCoord v (Fin.last d)) = restrictVert v := by
  ext j
  have hne : j.castSucc ≠ Fin.last d := Fin.castSucc_ne_last j
  simp [restrictVert, flipCoord, Function.update, hne]

lemma extend_castSucc {d : ℕ} (b : Bool) (v : Fin d → Bool) (i : Fin d) :
    extendVert b v i.castSucc = v i := by
  simp [extendVert, i.isLt]

lemma extend_flip_castSucc {d : ℕ} (b : Bool) (v : Fin d → Bool) (i : Fin d) :
    flipCoord (extendVert b v) i.castSucc = extendVert b (flipCoord v i) := by
  ext j
  rcases eq_castSucc_or_last j with ⟨k, rfl⟩ | rfl
  · by_cases hk : k = i
    · subst hk
      simp [flipCoord, Function.update, extend_castSucc]
    · simp [flipCoord, Function.update, extend_castSucc, hk,
        (Fin.castSucc_injective d).ne hk]
  · have hne : i.castSucc ≠ Fin.last d := Fin.castSucc_ne_last i
    simp [flipCoord, Function.update, extend_last, hne]
    intro hfalse
    exact (hne hfalse.symm).elim

lemma exists_z_last {d r : ℕ} {X : Submodule ℚ (Fin (d + 1) → ℚ)}
    (hX : GoodSpace (d + 1) r X) (hrd : r ≤ d) :
    ∃ z ∈ X, lastCoord z ≠ 0 := by
  obtain ⟨S, hSsub, hScard⟩ :=
    Finset.exists_subset_card_eq (s := (univ : Finset (Fin d))) (n := r)
      (by rw [card_univ, Fintype.card_fin]; exact hrd)
  let T := insert (Fin.last d) (S.image Fin.castSucc)
  have hnot : Fin.last d ∉ S.image Fin.castSucc := by
    intro h
    obtain ⟨i, _, hi⟩ := mem_image.mp h
    have : (i : ℕ) = d := by
      simpa [Fin.val_last, Fin.coe_castSucc] using congrArg Fin.val hi
    exact (Nat.ne_of_lt i.isLt) this
  have hTcard : T.card = r + 1 := by
    rw [Finset.card_insert_of_notMem hnot,
      card_image_of_injective _ (Fin.castSucc_injective _), hScard]
  obtain ⟨z, hzX, hsup⟩ := exists_exact_support hX T hTcard
  have hTmem : Fin.last d ∈ T := mem_insert_self _ _
  have : Fin.last d ∈ coordSupport z := by
    rwa [hsup]
  exact ⟨z, hzX, (mem_filter.mp this).2⟩

def reindexWE {r d : ℕ} (hr : 0 < r) (hrd : r ≤ d) :
    (Fin (w r d + w (r - 1) d) → ℚ) ≃ₗ[ℚ] (Fin (w r (d + 1)) → ℚ) where
  toFun x i := x (Fin.cast (w_succ hr hrd) i)
  invFun y j := y (Fin.cast (w_succ hr hrd).symm j)
  left_inv := by
    intro x
    ext j
    simp
  right_inv := by
    intro y
    ext i
    simp
  map_add' := by
    intro x y
    ext i
    simp
  map_smul' := by
    intro a x
    ext i
    simp [RingHom.id_apply]

lemma reindexWE_span_top {r d : ℕ} (hr : 0 < r) (hrd : r ≤ d)
    {S : Set (Fin (w r d + w (r - 1) d) → ℚ)}
    (hS : Submodule.span ℚ S = ⊤) :
    Submodule.span ℚ (reindexWE hr hrd '' S) = ⊤ := by
  have : Submodule.span ℚ (reindexWE hr hrd '' S) =
      (⊤ : Submodule ℚ (Fin (w r d + w (r - 1) d) → ℚ)).map (reindexWE hr hrd).toLinearMap := by
    rw [← hS, Submodule.map_span]
    rfl
  rw [this, Submodule.map_top, LinearMap.range_eq_top]
  exact (reindexWE hr hrd).surjective

lemma inlVec_single {n m : ℕ} (i : Fin n) (a : ℚ) :
    inlVec (n := n) (m := m) (Pi.single i a) =
      Pi.single ⟨(i : ℕ), Nat.lt_add_right m i.isLt⟩ a := by
  ext j
  by_cases h : (j : ℕ) < n
  · simp only [inlVec, h, ↓reduceDIte, Pi.single_apply]
    have hiff : (⟨(j : ℕ), h⟩ : Fin n) = i ↔
        j = ⟨(i : ℕ), Nat.lt_add_right m i.isLt⟩ := by
      constructor
      · intro hij
        apply Fin.ext
        change (j : ℕ) = (i : ℕ)
        exact congrArg Fin.val hij
      · intro hij
        apply Fin.ext
        change ((⟨(j : ℕ), h⟩ : Fin n) : ℕ) = (i : ℕ)
        have : (j : ℕ) = (i : ℕ) := congrArg Fin.val hij
        exact this
    exact if_congr hiff rfl rfl
  · have hne : (⟨(i : ℕ), Nat.lt_add_right m i.isLt⟩ : Fin (n + m)) ≠ j := by
      intro eq
      have hj : (j : ℕ) = (i : ℕ) := (congrArg Fin.val eq).symm
      exact h (hj ▸ i.isLt)
    simp only [inlVec, h, ↓reduceDIte, Pi.single_apply]
    rw [if_neg (Ne.symm hne)]

lemma inrVec_single {n m : ℕ} (i : Fin m) (a : ℚ) :
    inrVec (n := n) (m := m) (Pi.single i a) =
      Pi.single ⟨n + (i : ℕ), Nat.add_lt_add_left i.isLt n⟩ a := by
  ext j
  have hiv : ((⟨n + (i : ℕ), Nat.add_lt_add_left i.isLt n⟩ : Fin (n + m)) : ℕ) = n + (i : ℕ) :=
    rfl
  by_cases h : n ≤ (j : ℕ)
  · simp only [inrVec, h, ↓reduceDIte, Pi.single_apply]
    have hvj : ((⟨(j : ℕ) - n, Nat.sub_lt_left_of_lt_add h j.isLt⟩ : Fin m) : ℕ) =
        (j : ℕ) - n := rfl
    have hiff :
        (⟨(j : ℕ) - n, Nat.sub_lt_left_of_lt_add h j.isLt⟩ : Fin m) = i ↔
          j = ⟨n + (i : ℕ), Nat.add_lt_add_left i.isLt n⟩ := by
      constructor
      · intro hij
        refine Fin.ext ?_
        have hijv : ((⟨(j : ℕ) - n, Nat.sub_lt_left_of_lt_add h j.isLt⟩ : Fin m) : ℕ) =
            (i : ℕ) := Fin.ext_iff.mp hij
        rw [hiv, ← hijv, hvj, Nat.add_sub_of_le h]
      · intro hij
        refine Fin.ext ?_
        have hijv : (j : ℕ) = n + (i : ℕ) := by
          have := Fin.ext_iff.mp hij
          rw [hiv] at this
          exact this
        rw [hvj, hijv, Nat.add_sub_cancel_left]
    exact if_congr hiff rfl rfl
  · have hne : (⟨n + (i : ℕ), Nat.add_lt_add_left i.isLt n⟩ : Fin (n + m)) ≠ j := by
      intro eq
      have : n + (i : ℕ) = (j : ℕ) := by rw [← hiv, eq]
      omega
    simp only [inrVec, h, ↓reduceDIte, Pi.single_apply]
    rw [if_neg (Ne.symm hne)]

lemma span_single_eq_top (n : ℕ) :
    Submodule.span ℚ (Set.range fun k : Fin n => Pi.single k (1 : ℚ)) = ⊤ := by
  have h :
      Submodule.span ℚ (Set.range fun k : Fin n => Pi.basisFun ℚ (Fin n) k) = ⊤ :=
    (Pi.basisFun ℚ (Fin n)).span_eq
  simp_rw [Pi.basisFun_apply] at h
  exact h

lemma range_inl_inr_span_top (n m : ℕ) :
    LinearMap.range (inlLM n m) ⊔ LinearMap.range (inrLM n m) = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro x
  have hx : x = ∑ k : Fin (n + m), x k • Pi.single k (1 : ℚ) := by
    ext i
    simp [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_univ]
  rw [hx]
  refine Submodule.sum_mem _ ?_
  intro k _
  rcases lt_or_ge (k : ℕ) n with hk | hk
  · have hk' : ((⟨k, Nat.lt_add_right m hk⟩ : Fin (n + m)) : ℕ) = (k : ℕ) := rfl
    have heq : (⟨(k : ℕ), Nat.lt_add_right m hk⟩ : Fin (n + m)) = k := Fin.ext hk'
    have : Pi.single k (1 : ℚ) =
        inlLM n m (Pi.single ⟨(k : ℕ), hk⟩ (1 : ℚ)) := by
      rw [inlLM, LinearMap.coe_mk, AddHom.coe_mk, inlVec_single, heq]
    rw [this, ← map_smul]
    exact Submodule.mem_sup_left (LinearMap.mem_range.mpr ⟨_, rfl⟩)
  · have hik : (k : ℕ) - n < m := Nat.sub_lt_left_of_lt_add hk k.isLt
    have hv : ((⟨n + ((k : ℕ) - n), Nat.add_lt_add_left hik n⟩ : Fin (n + m)) : ℕ) =
        n + ((k : ℕ) - n) := rfl
    have heq : (⟨n + ((k : ℕ) - n), Nat.add_lt_add_left hik n⟩ : Fin (n + m)) = k :=
      Fin.ext (by rw [hv, Nat.add_sub_of_le hk])
    have : Pi.single k (1 : ℚ) =
        inrLM n m (Pi.single ⟨(k : ℕ) - n, hik⟩ (1 : ℚ)) := by
      rw [inrLM, LinearMap.coe_mk, AddHom.coe_mk, inrVec_single, heq]
    rw [this, ← map_smul]
    exact Submodule.mem_sup_right (LinearMap.mem_range.mpr ⟨_, rfl⟩)

lemma span_inl_inr {n m : ℕ}
    {S : Set (Fin n → ℚ)} {T : Set (Fin m → ℚ)}
    (hS : Submodule.span ℚ S = ⊤) (hT : Submodule.span ℚ T = ⊤) :
    Submodule.span ℚ (inlVec (n := n) (m := m) '' S ∪ inrVec (n := n) (m := m) '' T) = ⊤ := by
  have h1 : Submodule.span ℚ (inlVec (n := n) (m := m) '' S) =
      LinearMap.range (inlLM n m) := by
    have : inlVec (n := n) (m := m) '' S = ⇑(inlLM n m) '' S := rfl
    rw [this, ← Submodule.map_span, hS, Submodule.map_top]
  have h2 : Submodule.span ℚ (inrVec (n := n) (m := m) '' T) =
      LinearMap.range (inrLM n m) := by
    have : inrVec (n := n) (m := m) '' T = ⇑(inrLM n m) '' T := rfl
    rw [this, ← Submodule.map_span, hT, Submodule.map_top]
  rw [Submodule.span_union, h1, h2, range_inl_inr_span_top]


noncomputable def fRaw {d r : ℕ} {X : Submodule ℚ (Fin (d + 1) → ℚ)}
    (z : Fin (d + 1) → ℚ) (hz : lastCoord z ≠ 0)
    (L0 : EdgeLabelling d r (X.map ((πCoord d).comp (Tz z hz))))
    (L1 : EdgeLabelling d (r - 1) (X.map (πCoord d)))
    (v : Fin (d + 1) → Bool) (i : Fin (d + 1)) :
    Fin (w r d + w (r - 1) d) → ℚ :=
  if h : (i : ℕ) < d then
    if v (Fin.last d) then
      inlLM (w r d) (w (r - 1) d) (L0.f (restrictVert v) ⟨i, h⟩)
        + inrLM (w r d) (w (r - 1) d) (L1.f (restrictVert v) ⟨i, h⟩)
    else
      inlLM (w r d) (w (r - 1) d) (L0.f (restrictVert v) ⟨i, h⟩)
  else
    - (1 / lastCoord z) •
        ∑ i' : Fin d, z i'.castSucc •
          inlLM (w r d) (w (r - 1) d) (L0.f (restrictVert v) i')

lemma fRaw_castSucc {d r : ℕ} {X : Submodule ℚ (Fin (d + 1) → ℚ)}
    (z : Fin (d + 1) → ℚ) (hz : lastCoord z ≠ 0)
    (L0 : EdgeLabelling d r (X.map ((πCoord d).comp (Tz z hz))))
    (L1 : EdgeLabelling d (r - 1) (X.map (πCoord d)))
    (v : Fin (d + 1) → Bool) (i : Fin d) :
    fRaw z hz L0 L1 v i.castSucc =
      if v (Fin.last d) then
        inlLM (w r d) (w (r - 1) d) (L0.f (restrictVert v) i)
          + inrLM (w r d) (w (r - 1) d) (L1.f (restrictVert v) i)
      else
        inlLM (w r d) (w (r - 1) d) (L0.f (restrictVert v) i) := by
  have h : ((i.castSucc : ℕ) < d) := i.isLt
  simp [fRaw, h]

lemma fRaw_last {d r : ℕ} {X : Submodule ℚ (Fin (d + 1) → ℚ)}
    (z : Fin (d + 1) → ℚ) (hz : lastCoord z ≠ 0)
    (L0 : EdgeLabelling d r (X.map ((πCoord d).comp (Tz z hz))))
    (L1 : EdgeLabelling d (r - 1) (X.map (πCoord d)))
    (v : Fin (d + 1) → Bool) :
    fRaw z hz L0 L1 v (Fin.last d) =
      - (1 / lastCoord z) •
          ∑ i' : Fin d, z i'.castSucc •
            inlLM (w r d) (w (r - 1) d) (L0.f (restrictVert v) i') := by
  have : ¬ ((Fin.last d : ℕ) < d) := by simp [Fin.val_last]
  simp [fRaw, this]

lemma fRaw_consistent {d r : ℕ} {X : Submodule ℚ (Fin (d + 1) → ℚ)}
    (z : Fin (d + 1) → ℚ) (hz : lastCoord z ≠ 0)
    (L0 : EdgeLabelling d r (X.map ((πCoord d).comp (Tz z hz))))
    (L1 : EdgeLabelling d (r - 1) (X.map (πCoord d)))
    (v : Fin (d + 1) → Bool) (i : Fin (d + 1)) :
    fRaw z hz L0 L1 v i = fRaw z hz L0 L1 (flipCoord v i) i := by
  rcases eq_castSucc_or_last i with ⟨i', rfl⟩ | rfl
  · have hlast : flipCoord v i'.castSucc (Fin.last d) = v (Fin.last d) := by
      have hne : i'.castSucc ≠ Fin.last d := Fin.castSucc_ne_last i'
      simp [flipCoord, Function.update, hne]
      intro hfalse
      exact (hne hfalse.symm).elim
    rw [fRaw_castSucc, fRaw_castSucc, restrict_flip_castSucc, hlast]
    split_ifs
    · rw [L0.consistent, L1.consistent]
    · rw [L0.consistent]
  · rw [fRaw_last, fRaw_last, restrict_flip_last]


lemma smul_fRaw_last {d r : ℕ} {X : Submodule ℚ (Fin (d + 1) → ℚ)}
    (z : Fin (d + 1) → ℚ) (hz : lastCoord z ≠ 0)
    (L0 : EdgeLabelling d r (X.map ((πCoord d).comp (Tz z hz))))
    (L1 : EdgeLabelling d (r - 1) (X.map (πCoord d)))
    (v : Fin (d + 1) → Bool) (x : Fin (d + 1) → ℚ) :
    lastCoord x • fRaw z hz L0 L1 v (Fin.last d) =
      - (lastCoord x / lastCoord z) •
        inlLM (w r d) (w (r - 1) d)
          (∑ i' : Fin d, z i'.castSucc • L0.f (restrictVert v) i') := by
  rw [fRaw_last, smul_smul]
  have hsum :
      (∑ i' : Fin d, z i'.castSucc •
          inlLM (w r d) (w (r - 1) d) (L0.f (restrictVert v) i')) =
        inlLM (w r d) (w (r - 1) d)
          (∑ i' : Fin d, z i'.castSucc • L0.f (restrictVert v) i') := by
    simp [map_smul, map_sum]
  rw [hsum]
  have hmul : lastCoord x * -(1 / lastCoord z) = -(lastCoord x / lastCoord z) := by
    field_simp [hz]
  rw [hmul, neg_smul]

lemma fRaw_Q2 {d r : ℕ} {X : Submodule ℚ (Fin (d + 1) → ℚ)}
    (z : Fin (d + 1) → ℚ) (hzX : z ∈ X) (hz : lastCoord z ≠ 0)
    (L0 : EdgeLabelling d r (X.map ((πCoord d).comp (Tz z hz))))
    (L1 : EdgeLabelling d (r - 1) (X.map (πCoord d)))
    (v : Fin (d + 1) → Bool) (x : Fin (d + 1) → ℚ) (hx : x ∈ X) :
    ∑ i : Fin (d + 1), x i • fRaw z hz L0 L1 v i = 0 := by
  have hsplit :=
    Fin.sum_univ_castSucc (fun i : Fin (d + 1) => x i • fRaw z hz L0 L1 v i)
  rw [hsplit]
  have hz0 : lastCoord z ≠ 0 := hz
  have hTz : predCoord (Tz z hz x) ∈ X.map ((πCoord d).comp (Tz z hz)) :=
    Submodule.mem_map.mpr ⟨x, hx, rfl⟩
  have hπ : predCoord x ∈ X.map (πCoord d) :=
    Submodule.mem_map.mpr ⟨x, hx, rfl⟩
  have hL0 :
      ∑ i' : Fin d, predCoord (Tz z hz x) i' • L0.f (restrictVert v) i' = 0 :=
    L0.Q2 (restrictVert v) _ hTz
  -- predCoord (Tz x) i = x i.cs - (x last / z last) * z i.cs
  have hpred : ∀ i' : Fin d,
      predCoord (Tz z hz x) i' =
        x i'.castSucc - (lastCoord x / lastCoord z) * z i'.castSucc := by
    intro i'
    simp [predCoord, Tz, lastCoord, smul_eq_mul]
  have hlastf := fRaw_last z hz L0 L1 v
  by_cases hb : v (Fin.last d)
  · have hf : ∀ i' : Fin d,
        fRaw z hz L0 L1 v i'.castSucc =
          inlLM (w r d) (w (r - 1) d) (L0.f (restrictVert v) i')
            + inrLM (w r d) (w (r - 1) d) (L1.f (restrictVert v) i') := by
      intro i'
      simpa [hb] using fRaw_castSucc z hz L0 L1 v i'
    have hL1 :
        ∑ i' : Fin d, predCoord x i' • L1.f (restrictVert v) i' = 0 :=
      L1.Q2 (restrictVert v) _ hπ
    -- rewrite the sum
    have hsum1 :
        (∑ i' : Fin d, x i'.castSucc • fRaw z hz L0 L1 v i'.castSucc)
          + lastCoord x • fRaw z hz L0 L1 v (Fin.last d) = 0 := by
      simp_rw [hf]
      -- distribute
      have :
          (∑ i' : Fin d,
              x i'.castSucc •
                (inlLM (w r d) (w (r - 1) d) (L0.f (restrictVert v) i')
                  + inrLM (w r d) (w (r - 1) d) (L1.f (restrictVert v) i')))
            =
              inlLM (w r d) (w (r - 1) d)
                  (∑ i' : Fin d, x i'.castSucc • L0.f (restrictVert v) i')
              + inrLM (w r d) (w (r - 1) d)
                  (∑ i' : Fin d, x i'.castSucc • L1.f (restrictVert v) i') := by
        simp_rw [smul_add]
        rw [Finset.sum_add_distrib]
        simp [map_smul, map_sum]
      rw [this]
      -- last term
      rw [smul_fRaw_last z hz L0 L1 v x]
      -- inl(sum x L0) - (x_last/z_last) inl(sum z L0) + inr(sum x L1)
      have hinr :
          inrLM (w r d) (w (r - 1) d)
              (∑ i' : Fin d, x i'.castSucc • L1.f (restrictVert v) i') = 0 := by
        have : (∑ i' : Fin d, x i'.castSucc • L1.f (restrictVert v) i') =
            ∑ i' : Fin d, predCoord x i' • L1.f (restrictVert v) i' := by
          simp [predCoord]
        rw [this, hL1, map_zero]
      have hinl :
          inlLM (w r d) (w (r - 1) d)
              (∑ i' : Fin d, x i'.castSucc • L0.f (restrictVert v) i')
            - (lastCoord x / lastCoord z) •
                inlLM (w r d) (w (r - 1) d)
                  (∑ i' : Fin d, z i'.castSucc • L0.f (restrictVert v) i') = 0 := by
        rw [← map_smul, ← map_sub]
        have : (∑ i' : Fin d, x i'.castSucc • L0.f (restrictVert v) i')
            - (lastCoord x / lastCoord z) •
              (∑ i' : Fin d, z i'.castSucc • L0.f (restrictVert v) i') =
            ∑ i' : Fin d, predCoord (Tz z hz x) i' • L0.f (restrictVert v) i' := by
          simp_rw [hpred, sub_smul]
          rw [Finset.sum_sub_distrib]
          congr 1
          simp [smul_smul, Finset.smul_sum]
        rw [this, hL0, map_zero]
      rw [hinr, add_zero]
      simpa [sub_eq_add_neg] using hinl
    exact hsum1
  · have hf : ∀ i' : Fin d,
        fRaw z hz L0 L1 v i'.castSucc =
          inlLM (w r d) (w (r - 1) d) (L0.f (restrictVert v) i') := by
      intro i'
      simpa [hb] using fRaw_castSucc z hz L0 L1 v i'
    have hsum1 :
        (∑ i' : Fin d, x i'.castSucc • fRaw z hz L0 L1 v i'.castSucc)
          + lastCoord x • fRaw z hz L0 L1 v (Fin.last d) = 0 := by
      simp_rw [hf]
      have :
          (∑ i' : Fin d,
              x i'.castSucc •
                inlLM (w r d) (w (r - 1) d) (L0.f (restrictVert v) i'))
            =
              inlLM (w r d) (w (r - 1) d)
                (∑ i' : Fin d, x i'.castSucc • L0.f (restrictVert v) i') := by
        simp [map_sum, map_smul]
      rw [this]
      rw [smul_fRaw_last z hz L0 L1 v x]
      have hneg :
          - (lastCoord x / lastCoord z) •
              inlLM (w r d) (w (r - 1) d)
                (∑ i' : Fin d, z i'.castSucc • L0.f (restrictVert v) i') =
            inlLM (w r d) (w (r - 1) d)
              (- (lastCoord x / lastCoord z) •
                ∑ i' : Fin d, z i'.castSucc • L0.f (restrictVert v) i') := by
        simp [map_smul]
      rw [hneg, ← map_add]
      have hadd :
          (∑ i' : Fin d, x i'.castSucc • L0.f (restrictVert v) i')
            + (- (lastCoord x / lastCoord z) •
              ∑ i' : Fin d, z i'.castSucc • L0.f (restrictVert v) i') =
            (∑ i' : Fin d, x i'.castSucc • L0.f (restrictVert v) i')
              - (lastCoord x / lastCoord z) •
                (∑ i' : Fin d, z i'.castSucc • L0.f (restrictVert v) i') := by
        simp [sub_eq_add_neg]
      rw [hadd]
      have : (∑ i' : Fin d, x i'.castSucc • L0.f (restrictVert v) i')
          - (lastCoord x / lastCoord z) •
            (∑ i' : Fin d, z i'.castSucc • L0.f (restrictVert v) i') =
          ∑ i' : Fin d, predCoord (Tz z hz x) i' • L0.f (restrictVert v) i' := by
        simp_rw [hpred, sub_smul]
        rw [Finset.sum_sub_distrib]
        congr 1
        simp [Finset.smul_sum, smul_smul]
      rw [this, hL0, map_zero]
    exact hsum1

lemma fRaw_Q3 {d r : ℕ} {X : Submodule ℚ (Fin (d + 1) → ℚ)}
    (z : Fin (d + 1) → ℚ) (hz : lastCoord z ≠ 0)
    (L0 : EdgeLabelling d r (X.map ((πCoord d).comp (Tz z hz))))
    (L1 : EdgeLabelling d (r - 1) (X.map (πCoord d))) :
    Submodule.span ℚ (Set.range fun p : (Fin (d + 1) → Bool) × Fin (d + 1) =>
      fRaw z hz L0 L1 p.1 p.2) = ⊤ := by
  let S0 : Set (Fin (w r d) → ℚ) :=
    Set.range fun p : (Fin d → Bool) × Fin d => L0.f p.1 p.2
  let S1 : Set (Fin (w (r - 1) d) → ℚ) :=
    Set.range fun p : (Fin d → Bool) × Fin d => L1.f p.1 p.2
  have hS0 : Submodule.span ℚ S0 = ⊤ := L0.Q3
  have hS1 : Submodule.span ℚ S1 = ⊤ := L1.Q3
  let R := Set.range fun p : (Fin (d + 1) → Bool) × Fin (d + 1) =>
    fRaw z hz L0 L1 p.1 p.2
  have hinl : inlVec (n := w r d) (m := w (r - 1) d) '' S0 ⊆ R := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := (Set.mem_image _ _ _).mp hy
    obtain ⟨p, rfl⟩ := hs
    refine ⟨(extendVert false p.1, p.2.castSucc), ?_⟩
    have h := fRaw_castSucc z hz L0 L1 (extendVert false p.1) p.2
    simp [extend_last, restrict_extend] at h
    simpa [h, inlLM]
  have hinr_span : inrVec (n := w r d) (m := w (r - 1) d) '' S1 ⊆
      (Submodule.span ℚ R : Set _) := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := (Set.mem_image _ _ _).mp hy
    obtain ⟨p, rfl⟩ := hs
    have htrue := fRaw_castSucc z hz L0 L1 (extendVert true p.1) p.2
    have hfalse := fRaw_castSucc z hz L0 L1 (extendVert false p.1) p.2
    simp [extend_last, restrict_extend] at htrue hfalse
    have hRtrue : fRaw z hz L0 L1 (extendVert true p.1) p.2.castSucc ∈ R :=
      ⟨(extendVert true p.1, p.2.castSucc), rfl⟩
    have hRfalse : fRaw z hz L0 L1 (extendVert false p.1) p.2.castSucc ∈ R :=
      ⟨(extendVert false p.1, p.2.castSucc), rfl⟩
    have hdiff :
        inrVec (n := w r d) (m := w (r - 1) d) (L1.f p.1 p.2) =
          fRaw z hz L0 L1 (extendVert true p.1) p.2.castSucc
            - fRaw z hz L0 L1 (extendVert false p.1) p.2.castSucc := by
      rw [htrue, hfalse]
      simp [inlLM, inrLM]
      try abel
    rw [hdiff]
    exact Submodule.sub_mem _ (Submodule.subset_span hRtrue)
      (Submodule.subset_span hRfalse)
  have hsub :
      (inlVec (n := w r d) (m := w (r - 1) d) '' S0 ∪
        inrVec (n := w r d) (m := w (r - 1) d) '' S1) ⊆
        (Submodule.span ℚ R : Set _) := by
    intro y hy
    rcases hy with hy | hy
    · exact Submodule.subset_span (hinl hy)
    · exact hinr_span hy
  have htop := span_inl_inr (n := w r d) (m := w (r - 1) d) hS0 hS1
  exact eq_top_iff.mpr (htop.symm ▸ Submodule.span_le.2 hsub)

lemma labelling_succ {d r : ℕ} (hr : 0 < r) (hrd : r ≤ d)
    {X : Submodule ℚ (Fin (d + 1) → ℚ)} (hX : GoodSpace (d + 1) r X)
    (z : Fin (d + 1) → ℚ) (hzX : z ∈ X) (hz : lastCoord z ≠ 0)
    (L0 : EdgeLabelling d r (X.map ((πCoord d).comp (Tz z hz))))
    (L1 : EdgeLabelling d (r - 1) (X.map (πCoord d))) :
    Nonempty (EdgeLabelling (d + 1) r X) := by
  refine ⟨{
    f := fun v i => reindexWE hr hrd (fRaw z hz L0 L1 v i)
    consistent := ?_
    Q2 := ?_
    Q3 := ?_ }⟩
  · intro v i
    rw [fRaw_consistent]
  · intro v x hx
    have hraw0 := fRaw_Q2 z hzX hz L0 L1 v x hx
    have hsmul : ∀ i, x i • reindexWE hr hrd (fRaw z hz L0 L1 v i) =
        reindexWE hr hrd (x i • fRaw z hz L0 L1 v i) := fun i =>
      (map_smul (reindexWE hr hrd).toLinearMap (x i) (fRaw z hz L0 L1 v i)).symm
    simp_rw [hsmul]
    exact
      ((map_sum (reindexWE hr hrd).toLinearMap
          (fun i => x i • fRaw z hz L0 L1 v i) Finset.univ).symm.trans
        (by rw [hraw0, map_zero]))
  · have hraw := fRaw_Q3 z hz L0 L1
    have himg :
        Set.range (fun p : (Fin (d + 1) → Bool) × Fin (d + 1) =>
          reindexWE hr hrd (fRaw z hz L0 L1 p.1 p.2)) =
        ⇑(reindexWE hr hrd) ''
          Set.range (fun p : (Fin (d + 1) → Bool) × Fin (d + 1) =>
            fRaw z hz L0 L1 p.1 p.2) :=
      by
        convert Set.range_comp (reindexWE hr hrd)
          (fun p : (Fin (d + 1) → Bool) × Fin (d + 1) =>
            fRaw z hz L0 L1 p.1 p.2)
        rfl
    rw [himg]
    exact reindexWE_span_top hr hrd hraw

lemma exists_edgeLabelling :
    ∀ (d r : ℕ), r ≤ d → ∀ (X : Submodule ℚ (Fin d → ℚ)),
      GoodSpace d r X → Nonempty (EdgeLabelling d r X) := by
  intro d
  induction d with
  | zero =>
    intro r hr X hX
    have : r = 0 := Nat.eq_zero_of_le_zero hr
    subst this
    exact ⟨labelling_r_zero 0 X⟩
  | succ d ih =>
    intro r hrd X hX
    by_cases hr0 : r = 0
    · subst hr0
      exact ⟨labelling_r_zero (d + 1) X⟩
    · by_cases hreq : r = d + 1
      · subst hreq
        exact labelling_r_eq X hX
      · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
        have hrd' : r ≤ d := by omega
        obtain ⟨z, hzX, hz⟩ := exists_z_last hX hrd'
        obtain ⟨L0⟩ := ih r hrd'
          (X.map ((πCoord d).comp (Tz z hz))) (goodSpace_X0 hX hzX hz)
        obtain ⟨L1⟩ := ih (r - 1) (by omega) (X.map (πCoord d))
          (goodSpace_X1 hX hrpos)
        exact labelling_succ hrpos hrd' hX z hzX hz L0 L1


lemma dirEdge_same_vertex {d : ℕ} {v : Fin d → Bool} {i j : Fin d}
    (h : dirEdge v i = dirEdge v j) : i = j := by
  have hcases : (v = v ∧ flipCoord v i = flipCoord v j) ∨
      (v = flipCoord v j ∧ flipCoord v i = v) := by
    simpa [dirEdge, Sym2.eq_iff] using h
  rcases hcases with ⟨_, hflip⟩ | ⟨hv, _⟩
  · exact flipCoord_injective v hflip
  · exact (flipCoord_ne v j hv.symm).elim

lemma dirEdge_eq_or_flip {d : ℕ} {v w : Fin d → Bool} {i j : Fin d}
    (h : dirEdge v i = dirEdge w j) : i = j ∧ (w = v ∨ w = flipCoord v i) := by
  have hcases : (v = w ∧ flipCoord v i = flipCoord w j) ∨
      (v = flipCoord w j ∧ flipCoord v i = w) := by
    simpa [dirEdge, Sym2.eq_iff] using h
  rcases hcases with ⟨rfl, hflip⟩ | ⟨hv, hw⟩
  · exact ⟨flipCoord_injective v hflip, Or.inl rfl⟩
  · have hij : i = j := by
      by_contra hne
      have hfl : flipCoord (flipCoord w j) i = w := by
        simpa [hv] using hw
      have heval := congrFun hfl j
      have : ! w j = w j := by
        change (Function.update (flipCoord w j) i (! flipCoord w j i)) j = w j at heval
        rw [Function.update_of_ne (Ne.symm hne)] at heval
        simp [flipCoord, Function.update] at heval
      cases w j <;> simp at this
    subst hij
    exact ⟨rfl, Or.inr hw.symm⟩

lemma labelling_eq_of_dirEdge {d r : ℕ} {X : Submodule ℚ (Fin d → ℚ)}
    (L : EdgeLabelling d r X) {v w : Fin d → Bool} {i j : Fin d}
    (h : dirEdge v i = dirEdge w j) : L.f v i = L.f w j := by
  obtain ⟨rfl, hvw⟩ := dirEdge_eq_or_flip h
  rcases hvw with rfl | rfl
  · rfl
  · exact L.consistent v i

lemma exists_dirEdge_pair {d : ℕ} {e : Sym2 (Fin d → Bool)}
    (he : e ∈ (hypercube d).edgeSet) :
    ∃ p : (Fin d → Bool) × Fin d, e = dirEdge p.1 p.2 := by
  obtain ⟨v, i, hv⟩ := exists_dirEdge_of_mem he
  exact ⟨(v, i), hv⟩

noncomputable def labelOf {d r : ℕ} {X : Submodule ℚ (Fin d → ℚ)}
    (L : EdgeLabelling d r X) (e : Sym2 (Fin d → Bool)) : Fin (w r d) → ℚ :=
  if h : e ∈ (hypercube d).edgeSet then
    let p := Classical.choose (exists_dirEdge_pair h)
    L.f p.1 p.2
  else
    0

lemma labelOf_dirEdge {d r : ℕ} {X : Submodule ℚ (Fin d → ℚ)}
    (L : EdgeLabelling d r X) (v : Fin d → Bool) (i : Fin d) :
    labelOf L (dirEdge v i) = L.f v i := by
  have he : dirEdge v i ∈ (hypercube d).edgeSet := dirEdge_mem v i
  simp [labelOf, he]
  have hch := Classical.choose_spec (exists_dirEdge_pair he)
  exact labelling_eq_of_dirEdge L hch.symm

lemma mem_incidence_iff_dirEdge {d : ℕ} (v : Fin d → Bool)
    (e : Sym2 (Fin d → Bool)) :
    e ∈ (hypercube d).incidenceSet v ↔ ∃ i, e = dirEdge v i := by
  constructor
  · intro h
    have hmem : e ∈ (hypercube d).edgeSet ∧ v ∈ e := by
      simpa [SimpleGraph.incidenceSet] using h
    obtain ⟨p, hp⟩ := exists_dirEdge_pair hmem.1
    have : v = p.1 ∨ v = flipCoord p.1 p.2 := by
      have : v ∈ dirEdge p.1 p.2 := by simpa [hp] using hmem.2
      simpa [dirEdge, Sym2.mem_iff] using this
    rcases this with rfl | hv
    · exact ⟨p.2, hp⟩
    · refine ⟨p.2, ?_⟩
      rw [hv, dirEdge_comm]
      exact hp
  · intro h
    obtain ⟨i, hi⟩ := h
    subst hi
    refine (Set.mem_sep_iff).mpr ⟨dirEdge_mem v i, ?_⟩
    simp [dirEdge]

lemma ncard_incidence_hypercube {d : ℕ} (v : Fin d → Bool) :
    ((hypercube d).incidenceSet v).ncard = d := by
  have hbi : (fun i : Fin d => dirEdge v i) '' Set.univ = (hypercube d).incidenceSet v := by
    ext e
    constructor
    · intro he
      obtain ⟨i, _, rfl⟩ := he
      exact (mem_incidence_iff_dirEdge v _).mpr ⟨i, rfl⟩
    · intro he
      obtain ⟨i, rfl⟩ := (mem_incidence_iff_dirEdge v e).mp he
      exact ⟨i, Set.mem_univ _, rfl⟩
  have hinj : Set.InjOn (fun i : Fin d => dirEdge v i) Set.univ := by
    intro i _ j _ hij
    exact dirEdge_same_vertex hij
  have := hinj.ncard_image
  rw [← hbi, this, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

lemma ncard_edgeSet_hypercube (d : ℕ) :
    (hypercube d).edgeSet.ncard = d * 2 ^ (d - 1) := by
  have hn : (hypercube d).edgeSet.ncard = #((hypercube d).edgeSet.toFinset) :=
    Set.ncard_eq_toFinset_card' _
  have heq : (hypercube d).edgeSet.toFinset = (hypercube d).edgeFinset := rfl
  rw [hn, heq, card_hypercube_edgeFinset]

lemma ge_wsat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r b : ℕ)
    (h : ∀ F : Set (Sym2 V), WeaklyStarSaturated G r F → b ≤ F.ncard) :
    b ≤ wsat G r := by
  have hs : {k | ∃ F : Set (Sym2 V), F.ncard = k ∧ WeaklyStarSaturated G r F}.Nonempty := by
    let F : Set (Sym2 V) := seedFinset G r (Set.univ : Set V)
    refine ⟨F.ncard, F, rfl, ?_⟩
    have hF : F ⊆ G.edgeSet := seedFinset_subset_edgeSet G r (Set.univ)
    have hsub : (Set.univ : Set V) ⊆ AF G r F := subset_AF_of_seed G r Set.univ
    have hpAF : Percolates G r (AF G r F) := Percolates.mono hsub (percolates_univ G r)
    exact weakly_star_saturated_of_AF_percolates G r hF hpAF
  refine (le_csInf hs ?_)
  intro k hk
  obtain ⟨F, rfl, hF⟩ := hk
  exact h F hF

lemma completesStar_impossible_of_eq {d : ℕ}
    (hdpos : 0 < d)
    {Eprev : Set (Sym2 (Fin d → Bool))} {e : Sym2 (Fin d → Bool)}
    (heF : e ∉ Eprev) (h : CompletesStar (hypercube d) d Eprev e) : False := by
  obtain ⟨v, hinc, hcard⟩ := h
  have hsub : (hypercube d).incidenceSet v ∩ Eprev ⊆
      (hypercube d).incidenceSet v \ {e} := by
    intro x hx
    exact ⟨hx.1, fun hxe => heF (hxe ▸ hx.2)⟩
  have hle : ((hypercube d).incidenceSet v ∩ Eprev).ncard ≤
      ((hypercube d).incidenceSet v \ {e}).ncard :=
    Set.ncard_le_ncard hsub
  have : ((hypercube d).incidenceSet v \ {e}).ncard =
      ((hypercube d).incidenceSet v).ncard - 1 :=
    Set.ncard_sdiff_singleton_of_mem hinc
  have hdeg : ((hypercube d).incidenceSet v).ncard = d := ncard_incidence_hypercube v
  have : ((hypercube d).incidenceSet v ∩ Eprev).ncard ≤ d - 1 := by omega
  omega

lemma ncard_F_of_full {d : ℕ} {F : Set (Sym2 (Fin d → Bool))}
    (hcover : ∀ e ∈ (hypercube d).edgeSet, e ∈ F) :
    d * 2 ^ (d - 1) ≤ F.ncard := by
  have : (hypercube d).edgeSet ⊆ F := hcover
  have : (hypercube d).edgeSet.ncard ≤ F.ncard := Set.ncard_le_ncard this
  rwa [ncard_edgeSet_hypercube] at this


noncomputable def dirAt {d : ℕ} (v : Fin d → Bool) {e : Sym2 (Fin d → Bool)}
    (h : e ∈ (hypercube d).incidenceSet v) : Fin d :=
  Classical.choose ((mem_incidence_iff_dirEdge v e).mp h)

lemma dirAt_spec {d : ℕ} (v : Fin d → Bool) {e : Sym2 (Fin d → Bool)}
    (h : e ∈ (hypercube d).incidenceSet v) : e = dirEdge v (dirAt v h) :=
  Classical.choose_spec ((mem_incidence_iff_dirEdge v e).mp h)

lemma exists_card_m {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    ∃ A : Set V, A.ncard = m G r ∧ Percolates G r A := by
  have hs : {k | ∃ A : Set V, A.ncard = k ∧ Percolates G r A}.Nonempty := by
    refine ⟨(Set.univ : Set V).ncard, ?_⟩
    exact ⟨Set.univ, rfl, percolates_univ G r⟩
  exact Nat.sInf_mem hs

lemma wsat_le_mul_m {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) : wsat G r ≤ r * m G r := by
  obtain ⟨A, hA, hp⟩ := exists_card_m G r
  have := wsat_le_mul_of_percolates G r hp
  rwa [hA] at this

lemma wsat_ge_weight {d r : ℕ} (hrd : r ≤ d)
    {X : Submodule ℚ (Fin d → ℚ)} (L : EdgeLabelling d r X)
    (hX : GoodSpace d r X) :
    w r d ≤ wsat (hypercube d) r := by
  refine ge_wsat (hypercube d) r (w r d) ?_
  intro F hsat
  obtain ⟨hFsub, n, es, hinj, hesF, hcover, hstar⟩ := hsat
  by_cases hreq : r = d
  · have hrdef : r = d := hreq
    by_cases hd0 : d = 0
    · subst hd0
      have : r = 0 := by rw [hrdef]
      simp [this, w_zero_left]
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      rw [hrdef]
      cases n with
      | zero =>
        have hfull : ∀ e ∈ (hypercube d).edgeSet, e ∈ F := by
          intro e he
          rcases hcover e he with h | ⟨i, _⟩
          · exact h
          · exact Fin.elim0 i
        have := ncard_F_of_full hfull
        simpa [w_eq_when_eq] using this
      | succ n' =>
        have heNot : es 0 ∉ F := by
          have hsd : es 0 ∈ (hypercube d).edgeSet ∧ es 0 ∉ F := by
            simpa [Set.mem_sdiff] using hesF (0 : Fin (n' + 1))
          exact hsd.2
        have hempty : es '' {j : Fin (n' + 1) | (j : ℕ) < 0} = (∅ : Set _) := by
          ext e; simp
        have thisC : CompletesStar (hypercube d) d F (es 0) := by
          simpa [hempty, hrdef] using hstar (0 : Fin (n' + 1))
        exact (completesStar_impossible_of_eq hdpos heNot thisC).elim
  · have hrltd : r < d := lt_of_le_of_ne hrd hreq
    let W : Submodule ℚ (Fin (w r d) → ℚ) := Submodule.span ℚ (labelOf L '' F)
    have hFinW : ∀ {v : Fin d → Bool} {k : Fin d},
        dirEdge v k ∈ F → L.f v k ∈ W := by
      intro v k hk
      have : labelOf L (dirEdge v k) ∈ labelOf L '' F := ⟨_, hk, rfl⟩
      simpa [labelOf_dirEdge] using (Submodule.subset_span this)
    have hesW : ∀ i : Fin n, labelOf L (es i) ∈ W := by
      have aux : ∀ k : ℕ, ∀ i : Fin n, (i : ℕ) = k → labelOf L (es i) ∈ W := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro i hik
          subst hik
          obtain ⟨v, hinc, hrcard⟩ := hstar i
          obtain ⟨i0, hi0⟩ := (mem_incidence_iff_dirEdge v (es i)).mp hinc
          let Eprev : Set (Sym2 (Fin d → Bool)) :=
            F ∪ es '' {j : Fin n | (j : ℕ) < (i : ℕ)}
          have heNot : es i ∉ Eprev := by
            intro hmem
            have hmem' : es i ∈ F ∨ ∃ j : Fin n, (j : ℕ) < (i : ℕ) ∧ es j = es i := by
              simpa [Eprev] using hmem
            rcases hmem' with hF | ⟨j, hjlt, hj⟩
            · have hsd : es i ∈ (hypercube d).edgeSet ∧ es i ∉ F := by
                simpa [Set.mem_sdiff] using hesF i
              exact hsd.2 hF
            · have : j = i := hinj hj
              have hjlt' : (j : ℕ) < (j : ℕ) := by simpa [this] using hjlt
              exact Nat.lt_irrefl _ hjlt'
          let Inc := ((hypercube d).incidenceSet v ∩ Eprev).toFinset
          have hInc : r ≤ Inc.card := by
            have : Inc.card = ((hypercube d).incidenceSet v ∩ Eprev).ncard :=
              (Set.ncard_eq_toFinset_card' _).symm
            -- ncard_eq_toFinset_card' : ncard = toFinset.card, so this is backwards?
            have hn : ((hypercube d).incidenceSet v ∩ Eprev).ncard = Inc.card :=
              Set.ncard_eq_toFinset_card' _
            rw [← hn]
            exact hrcard
          obtain ⟨S, hSsub, hScard⟩ :=
            Finset.exists_subset_card_eq (s := Inc) (n := r) hInc
          have hSinc : ∀ {e}, e ∈ S → e ∈ (hypercube d).incidenceSet v := by
            intro e he
            have : e ∈ Inc := hSsub he
            have : e ∈ (hypercube d).incidenceSet v ∩ Eprev :=
              Set.mem_toFinset.mp this
            exact this.1
          have hSprev : ∀ {e}, e ∈ S → e ∈ Eprev := by
            intro e he
            have : e ∈ Inc := hSsub he
            exact (Set.mem_toFinset.mp this).2
          let T : Finset (Fin d) :=
            insert i0 (S.attach.image fun s => dirAt v (hSinc s.property))
          have hi0not : i0 ∉ S.attach.image (fun s => dirAt v (hSinc s.property)) := by
            intro hmem
            obtain ⟨s, _, hsdir⟩ := Finset.mem_image.mp hmem
            have heq : es i = s.1 := by
              calc es i
                  = dirEdge v i0 := hi0
                _ = dirEdge v (dirAt v (hSinc s.property)) := by rw [hsdir]
                _ = s.1 := (dirAt_spec v (hSinc s.property)).symm
            have : es i ∈ Eprev := by
              rw [heq]
              exact hSprev s.property
            exact heNot this
          have hTcard : T.card = r + 1 := by
            rw [Finset.card_insert_of_notMem hi0not, Finset.card_image_of_injective]
            · simpa [Finset.card_attach] using hScard
            · intro a b hab
              apply Subtype.ext
              have ha := dirAt_spec v (hSinc a.property)
              have hb := dirAt_spec v (hSinc b.property)
              have : a.1 = b.1 := by
                rw [ha, hb]
                exact congrArg (dirEdge v) hab
              exact this
          obtain ⟨x, hxX, hsup⟩ := exists_exact_support hX T hTcard
          have hi0T : i0 ∈ T := Finset.mem_insert_self _ _
          have hxi0 : x i0 ≠ 0 := by
            have : i0 ∈ coordSupport x := by simpa [hsup] using hi0T
            exact (mem_filter.mp this).2
          have hQ : ∑ k : Fin d, x k • L.f v k = 0 := L.Q2 v x hxX
          have hsumT : ∑ k : Fin d, x k • L.f v k = ∑ k ∈ T, x k • L.f v k := by
            refine (Finset.sum_subset (Finset.subset_univ T) ?_).symm
            intro k _ hk
            have : k ∉ coordSupport x := by
              intro hmem
              have : k ∈ T := by simpa [hsup] using hmem
              exact hk this
            have : x k = 0 := by
              have hne : ¬ x k ≠ 0 := by
                intro hx
                exact this (mem_filter.mpr ⟨mem_univ k, hx⟩)
              exact not_not.mp hne
            simp [this]
          have hsplit :
              x i0 • L.f v i0 + ∑ k ∈ T.erase i0, x k • L.f v k = 0 := by
            have hcomm :
                x i0 • L.f v i0 + ∑ k ∈ T.erase i0, x k • L.f v k =
                  ∑ k ∈ T, x k • L.f v k := by
              rw [add_comm, Finset.sum_erase_add _ _ hi0T]
            rw [hcomm, ← hsumT, hQ]
          have hf0 : L.f v i0 =
              -((x i0)⁻¹ • ∑ k ∈ T.erase i0, x k • L.f v k) := by
            have := eq_neg_of_add_eq_zero_left hsplit
            -- x i0 • f = - sum
            have hsmul := this
            -- apply (x i0)⁻¹ •
            have : L.f v i0 = (x i0)⁻¹ • (x i0 • L.f v i0) := by
              simp [smul_smul, inv_mul_cancel₀ hxi0]
            rw [this, hsmul, smul_neg]
          have hprevW : ∀ k ∈ T.erase i0, L.f v k ∈ W := by
            intro k hk
            have hkT : k ∈ T := Finset.mem_of_mem_erase hk
            have hk0 : k ≠ i0 := Finset.ne_of_mem_erase hk
            have : k ∈ S.attach.image (fun s => dirAt v (hSinc s.property)) := by
              simpa [T, Finset.mem_insert, hk0] using hkT
            obtain ⟨s, _, hsdir⟩ := Finset.mem_image.mp this
            have hek : dirEdge v k ∈ Eprev := by
              have hspec := dirAt_spec v (hSinc s.property)
              have : dirEdge v k = s.1 := by
                rw [← hsdir, ← hspec]
              rw [this]
              exact hSprev s.property
            have hek' : dirEdge v k ∈ F ∨
                ∃ j : Fin n, (j : ℕ) < (i : ℕ) ∧ es j = dirEdge v k := by
              simpa [Eprev] using hek
            rcases hek' with hF | ⟨j, hjlt, hj⟩
            · exact hFinW hF
            · have hjW : labelOf L (es j) ∈ W := ih (j : ℕ) hjlt j rfl
              have : es j = dirEdge v k := hj
              have : labelOf L (es j) = L.f v k := by
                rw [this, labelOf_dirEdge]
              rwa [← this]
          have hspan : L.f v i0 ∈ W := by
            rw [hf0]
            exact Submodule.neg_mem _
              (W.smul_mem _ (W.sum_mem fun k hk => W.smul_mem _ (hprevW k hk)))
          have : labelOf L (es i) = L.f v i0 := by
            rw [hi0, labelOf_dirEdge]
          rwa [this]
      intro i
      exact aux (i : ℕ) i rfl
    -- all labels of all edges lie in W, so Q3 ⊆ W and W = ⊤
    have hall : ∀ v k, L.f v k ∈ W := by
      intro v k
      have he : dirEdge v k ∈ (hypercube d).edgeSet := dirEdge_mem v k
      rcases hcover (dirEdge v k) he with hF | ⟨i, hi⟩
      · exact hFinW hF
      · have := hesW i
        have : labelOf L (es i) = L.f v k := by
          rw [hi, labelOf_dirEdge]
        rwa [← this]
    have htop : W = ⊤ := by
      have hleW : Submodule.span ℚ
          (Set.range fun p : (Fin d → Bool) × Fin d => L.f p.1 p.2) ≤ W := by
        rw [Submodule.span_le]
        intro y hy
        obtain ⟨p, rfl⟩ := hy
        exact hall p.1 p.2
      exact top_unique (L.Q3.symm.trans_le hleW)
    have hfin : Module.finrank ℚ W = w r d := by
      rw [htop, finrank_top]
      exact Module.finrank_fin_fun (R := ℚ)
    have hle : Module.finrank ℚ W ≤ F.ncard := by
      have : Module.finrank ℚ W ≤ (labelOf L '' F).toFinset.card := by
        haveI : Fintype (labelOf L '' F) := Fintype.ofFinite _
        convert finrank_span_le_card (R := ℚ) (labelOf L '' F)
      have hcard : (labelOf L '' F).toFinset.card ≤ F.toFinset.card := by
        have : (labelOf L '' F).toFinset = F.toFinset.image (labelOf L) := by
          ext y
          simp [Set.mem_toFinset, Set.mem_image]
        rw [this]
        exact Finset.card_image_le
      have : F.toFinset.card = F.ncard := (Set.ncard_eq_toFinset_card' F).symm
      omega
    rwa [hfin] at hle

theorem h1 : H1 := by
  intro d hd
  obtain ⟨X, hX⟩ := exists_goodSpace (ℓ := 4) (by omega : 4 ≤ d)
  obtain ⟨L⟩ := exists_edgeLabelling d 4 (by omega) X hX
  have hw : w 4 d ≤ wsat (hypercube d) 4 := wsat_ge_weight (by omega) L hX
  have hwm : w 4 d ≤ 4 * m (hypercube d) 4 :=
    le_trans hw (wsat_le_mul_m (hypercube d) 4)
  exact ceil_bound_from_weight hd hwm

end BootstrapMN
end

theorem OMA.solution :
    OMA.R_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube_R1.H1 :=
  BootstrapMN.h1
