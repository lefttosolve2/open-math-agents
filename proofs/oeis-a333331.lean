import OMAStatements.S_oeis_a333331
import Mathlib.Analysis.Convex.Hull
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic

/-!
# Proof of OEIS A333331

We prove both conjectures recorded in OEIS A333331 for all `n ≥ 1`:
1. `a n = choosable n`: the number of integer points in the convex hull of parking functions
   of length `n` equals the number of choosable loop-graphs on `n` labeled vertices with `n` edges.
2. The exponential generating function `E` of `a` satisfies `E^2 * (1 - T) = exp(T - T^2 / 2)`
   where `T = X * exp(T)` is the tree function.

## Strategy
- Part 1: We characterize the integer points of the parking function polytope by the polymatroid
  inequalities `1 ≤ x i` and `∑ i ∈ S, x i ≤ n * |S| - |S|.choose 2`, show via Hall's marriage
  theorem that shifting by `-1` yields the set `LSet` of partial-orientation indegree sequences
  of `K_n`, and prove by deletion-contraction on arbitrary multigraphs with loops that
  `|LSet E| = |CSet E|` where `CSet E` counts choosable loop-subgraphs of size `|V|`.
- Part 2: We characterize choosable loop-graphs with `n` edges as graphs whose connected
  components are unicyclic (either a rooted tree with a loop, or a cycle of length `≥ 3` of
  rooted trees), derive the differential equations for their e.g.f.s, and conclude by uniqueness
  of formal power series ODE solutions.
-/

namespace OMA.A333331Proof

open OMA.S_oeis_a333331

/-! ### Part 1.1: Polytope characterization of `PF_n ∩ ℤ^n` -/

/-- Upper bound `n * k - k.choose 2` on the sum of `k` coordinates of a parking function. -/
def pfBound (n k : ℕ) : ℤ :=
  (n : ℤ) * k - (k.choose 2 : ℤ)

/-- Integer point membership in the parking function polytope. -/
def InPF (n : ℕ) (x : Fin n → ℤ) : Prop :=
  (∀ i, 1 ≤ x i) ∧ ∀ S : Finset (Fin n), ∑ i ∈ S, x i ≤ pfBound n S.card

lemma pfBound_zero (n : ℕ) : pfBound n 0 = 0 := by
  simp [pfBound]

lemma pfBound_one (n : ℕ) : pfBound n 1 = n := by
  simp [pfBound, Nat.choose_one_right]

lemma pfBound_succ (n k : ℕ) : pfBound n (k + 1) - pfBound n k = (n : ℤ) - k := by
  simp only [pfBound, Nat.choose_succ_succ, Nat.choose_one_right]
  push_cast
  ring

lemma pfBound_sub_pred (n k : ℕ) (hk : 1 ≤ k) :
    pfBound n k - pfBound n (k - 1) = (n : ℤ) + 1 - k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := pfBound_succ n m
  have : m + 1 - 1 = m := by omega
  rw [this]
  push_cast at h ⊢
  linarith

lemma sum_min_eq_pfBound (n k : ℕ) (hk : k ≤ n) :
    ((∑ j ∈ Finset.range n, min k (n - j) : ℕ) : ℤ) = pfBound n k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0; simp [pfBound]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    by_cases hkn : k ≤ n
    · have hmin : min k (n + 1) = k := min_eq_left (by omega)
      rw [hmin]
      have hih := ih k hkn
      push_cast at hih ⊢
      rw [hih]
      simp only [pfBound]
      push_cast
      ring
    · have hkeq : k = n + 1 := by omega
      subst hkeq
      have hmin : min (n + 1) (n + 1) = n + 1 := min_self _
      rw [hmin]
      have hsum : ∑ j ∈ Finset.range n, min (n + 1) (n - j) =
          ∑ j ∈ Finset.range n, min n (n - j) := by
        apply Finset.sum_congr rfl
        intro j _
        omega
      rw [hsum]
      have hih := ih n le_rfl
      push_cast at hih ⊢
      rw [hih]
      have hsucc := pfBound_succ (n + 1) n
      simp only [pfBound] at hsucc ⊢
      push_cast at hsucc ⊢
      linarith

lemma isParking_le_n {n : ℕ} {f : Fin n → ℕ} (hf : IsParking n f) (i : Fin n) : f i ≤ n := by
  have hn : 1 ≤ n := by
    have := Fin.isLt i
    omega
  have hcard := hf.2 n hn le_rfl
  have hle : (Finset.univ.filter fun j : Fin n => f j ≤ n).card ≤ Finset.univ.card :=
    Finset.card_filter_le _ _
  have heq : Finset.univ.filter (fun j : Fin n => f j ≤ n) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simpa using hcard)
  have hi : i ∈ Finset.univ.filter (fun j : Fin n => f j ≤ n) := by rw [heq]; exact Finset.mem_univ i
  exact (Finset.mem_filter.mp hi).2

lemma isParking_inPF {n : ℕ} {f : Fin n → ℕ} (hf : IsParking n f) :
    InPF n (fun i => (f i : ℤ)) := by
  refine ⟨fun i => by dsimp only; exact_mod_cast hf.1 i, fun S => ?_⟩
  have hdouble : (∑ i ∈ S, f i) = ∑ j ∈ Finset.range n, (S.filter fun i => j < f i).card := by
    trans ∑ i ∈ S, ((Finset.range n).filter (fun j => j < f i)).card
    · apply Finset.sum_congr rfl
      intro i _
      have hle : f i ≤ n := isParking_le_n hf i
      have hfilt : (Finset.range n).filter (fun j => j < f i) = Finset.range (f i) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt, Finset.card_range]
    · simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
  have hbound : ∑ j ∈ Finset.range n, (S.filter fun i => j < f i).card ≤
      ∑ j ∈ Finset.range n, min S.card (n - j) := by
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_range] at hj
    apply le_min
    · exact Finset.card_filter_le _ _
    · by_cases hj0 : j = 0
      · subst hj0
        calc (S.filter fun i => 0 < f i).card ≤ S.card := Finset.card_filter_le _ _
          _ ≤ Fintype.card (Fin n) := Finset.card_le_univ S
          _ = n := Fintype.card_fin n
      · have hj1 : 1 ≤ j := by omega
        have hle := hf.2 j hj1 (by omega)
        have hsub : S.filter (fun i => j < f i) ⊆ Finset.univ.filter (fun i => ¬ f i ≤ j) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi ⊢
          exact hi.2
        have hcomp : (Finset.univ.filter (fun i => f i ≤ j)).card +
            (Finset.univ.filter (fun i => ¬ f i ≤ j)).card = n := by
          rw [Finset.card_filter_add_card_filter_not, Finset.card_fin]
        have h1 : (S.filter (fun i => j < f i)).card ≤
            (Finset.univ.filter (fun i => ¬ f i ≤ j)).card := Finset.card_le_card hsub
        omega
  have hS : S.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hcast : (∑ i ∈ S, (f i : ℤ)) = ((∑ i ∈ S, f i : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast, hdouble]
  calc ((∑ j ∈ Finset.range n, (S.filter fun i => j < f i).card : ℕ) : ℤ)
      ≤ ((∑ j ∈ Finset.range n, min S.card (n - j) : ℕ) : ℤ) := by exact_mod_cast hbound
    _ = pfBound n S.card := sum_min_eq_pfBound n S.card hS

lemma convexHull_subset_inPF (n : ℕ) (x : Fin n → ℤ)
    (hx : (fun i => (x i : ℝ)) ∈
      convexHull ℝ {y : Fin n → ℝ | ∃ f, IsParking n f ∧ y = fun i => (f i : ℝ)}) :
    InPF n x := by
  let C : Set (Fin n → ℝ) :=
    {y | (∀ i, (1 : ℝ) ≤ y i) ∧ ∀ S : Finset (Fin n), ∑ i ∈ S, y i ≤ (pfBound n S.card : ℝ)}
  have hconv : Convex ℝ C := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    refine ⟨fun i => ?_, fun S => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hy₁.1 i, hy₂.1 i]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : a * ∑ i ∈ S, y₁ i ≤ a * (pfBound n S.card : ℝ) :=
        mul_le_mul_of_nonneg_left (hy₁.2 S) ha
      have h2 : b * ∑ i ∈ S, y₂ i ≤ b * (pfBound n S.card : ℝ) :=
        mul_le_mul_of_nonneg_left (hy₂.2 S) hb
      have h3 : a * (pfBound n S.card : ℝ) + b * (pfBound n S.card : ℝ) = (pfBound n S.card : ℝ) := by
        rw [← add_mul, hab, one_mul]
      linarith
  have hsub : {y : Fin n → ℝ | ∃ f, IsParking n f ∧ y = fun i => (f i : ℝ)} ⊆ C := by
    rintro y ⟨f, hf, rfl⟩
    have hpf := isParking_inPF hf
    refine ⟨fun i => by dsimp only; exact_mod_cast hf.1 i, fun S => ?_⟩
    have h2 : (∑ i ∈ S, (f i : ℤ)) ≤ pfBound n S.card := hpf.2 S
    have h2' : ((∑ i ∈ S, (f i : ℤ) : ℤ) : ℝ) ≤ (pfBound n S.card : ℝ) := by exact_mod_cast h2
    simpa using h2'
  have hmem : (fun i => (x i : ℝ)) ∈ C := convexHull_min hsub hconv hx
  refine ⟨fun i => ?_, fun S => ?_⟩
  · have h1 : (1 : ℝ) ≤ (x i : ℝ) := hmem.1 i
    exact_mod_cast h1
  · have h2 : (∑ i ∈ S, (x i : ℝ)) ≤ (pfBound n S.card : ℝ) := hmem.2 S
    have h2' : ((∑ i ∈ S, x i : ℤ) : ℝ) ≤ (pfBound n S.card : ℝ) := by simpa using h2
    exact_mod_cast h2'

lemma inPF_le_n {n : ℕ} {x : Fin n → ℤ} (hx : InPF n x) (i : Fin n) : x i ≤ n := by
  have h := hx.2 {i}
  simpa [pfBound_one] using h

lemma inPF_mem_convexHull_aux (n : ℕ) :
    ∀ (d : ℕ) (x : Fin n → ℤ), InPF n x →
      n ^ 3 + 1 - ∑ i : Fin n, (x i).toNat ^ 2 ≤ d →
      (fun i => (x i : ℝ)) ∈
        convexHull ℝ {y : Fin n → ℝ | ∃ f, IsParking n f ∧ y = fun i => (f i : ℝ)}
  | d, x, hx, hd => by
    have hle : ∀ i, (x i).toNat ≤ n := fun i => by
      have h1 := hx.1 i
      have h2 := inPF_le_n hx i
      omega
    have hsum_le : ∑ i : Fin n, (x i).toNat ^ 2 ≤ n ^ 3 := by
      calc ∑ i : Fin n, (x i).toNat ^ 2
          ≤ ∑ _i : Fin n, n ^ 2 := Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (hle i) 2
        _ = n * n ^ 2 := by simp
        _ = n ^ 3 := by ring
    by_cases hex : ∃ u v : Fin n, u ≠ v ∧ x u = x v ∧ 2 ≤ x u
    · obtain ⟨u, v, huv, hxeq, hx2⟩ := hex
      have hnot_sep : ∀ S : Finset (Fin n), ∀ a b : Fin n,
          x a = x b → a ∈ S → b ∉ S → ∑ i ∈ S, x i < pfBound n S.card := by
        intro S a b hab ha hb
        by_contra hge
        have htight : ∑ i ∈ S, x i = pfBound n S.card := le_antisymm (hx.2 S) (not_lt.mp hge)
        have hSa : ∑ i ∈ S.erase a, x i ≤ pfBound n (S.erase a).card := hx.2 (S.erase a)
        have hSb : ∑ i ∈ insert b S, x i ≤ pfBound n (insert b S).card := hx.2 (insert b S)
        have hcard_pos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨a, ha⟩
        have hcard_erase : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem ha
        have hcard_ins : (insert b S).card = S.card + 1 := Finset.card_insert_of_notMem hb
        have hsum_erase : ∑ i ∈ S.erase a, x i + x a = ∑ i ∈ S, x i :=
          Finset.sum_erase_add S x ha
        have hsum_ins : ∑ i ∈ insert b S, x i = x b + ∑ i ∈ S, x i :=
          Finset.sum_insert hb
        have h1 : pfBound n S.card - pfBound n (S.card - 1) = (n : ℤ) + 1 - S.card :=
          pfBound_sub_pred n S.card hcard_pos
        have h2 : pfBound n (S.card + 1) - pfBound n S.card = (n : ℤ) - S.card :=
          pfBound_succ n S.card
        rw [hcard_erase] at hSa
        rw [hcard_ins] at hSb
        linarith
      let x₁ : Fin n → ℤ := Function.update (Function.update x u (x u + 1)) v (x v - 1)
      let x₂ : Fin n → ℤ := Function.update (Function.update x u (x u - 1)) v (x v + 1)
      have hInPF_swap : ∀ (a b : Fin n), a ≠ b → x a = x b → 2 ≤ x a →
          InPF n (Function.update (Function.update x a (x a + 1)) b (x b - 1)) := by
        intro a b hab hEq h2
        refine ⟨fun i => ?_, fun S => ?_⟩
        · by_cases hib : i = b
          · subst hib; simp only [Function.update_self]; omega
          · by_cases hia : i = a
            · subst hia; simp only [Function.update_of_ne hab, Function.update_self]; omega
            · simp only [Function.update_of_ne hib, Function.update_of_ne hia]; exact hx.1 i
        · have hsum_eq : ∑ i ∈ S, Function.update (Function.update x a (x a + 1)) b (x b - 1) i =
              (∑ i ∈ S, x i) + (if a ∈ S then 1 else 0) - (if b ∈ S then 1 else 0) := by
            have hstep : ∀ (g : Fin n → ℤ) (k : Fin n) (δ : ℤ),
                ∑ i ∈ S, Function.update g k (g k + δ) i =
                  (∑ i ∈ S, g i) + if k ∈ S then δ else 0 := by
              intro g k δ
              by_cases hk : k ∈ S
              · rw [if_pos hk, ← Finset.add_sum_erase _ _ hk, ← Finset.add_sum_erase _ g hk]
                simp only [Function.update_self]
                have hrest : ∑ i ∈ S.erase k, Function.update g k (g k + δ) i =
                    ∑ i ∈ S.erase k, g i := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
                rw [hrest]; ring
              · rw [if_neg hk, add_zero]
                apply Finset.sum_congr rfl
                intro i hi
                exact Function.update_of_ne (fun h => hk (by rwa [← h])) _ _
            have hb_val : Function.update x a (x a + 1) b = x b :=
              Function.update_of_ne hab.symm _ _
            have h1 := hstep (Function.update x a (x a + 1)) b (-1)
            rw [hb_val] at h1
            have h2 := hstep x a 1
            have hsub : x b + -1 = x b - 1 := by ring
            rw [hsub] at h1
            rw [h1, h2]
            split_ifs <;> ring
          rw [hsum_eq]
          by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
          · simp [haS, hbS, hx.2 S]
          · simp only [haS, hbS, ↓reduceIte, sub_zero]
            have hlt := hnot_sep S a b hEq haS hbS
            omega
          · simp only [haS, hbS, ↓reduceIte, add_zero]
            linarith [hx.2 S]
          · simp [haS, hbS, hx.2 S]
      have hx₁ : InPF n x₁ := hInPF_swap u v huv hxeq hx2
      have hx₂ : InPF n x₂ := by
        have h := hInPF_swap v u huv.symm hxeq.symm (by omega)
        have heq_fn : Function.update (Function.update x v (x v + 1)) u (x u - 1) = x₂ := by
          ext i
          by_cases hiv : i = v
          · subst hiv; simp [x₂, Function.update_of_ne huv.symm]
          · by_cases hiu : i = u
            · subst hiu; simp [x₂, Function.update_of_ne huv]
            · simp [x₂, Function.update_of_ne hiv, Function.update_of_ne hiu]
        rwa [heq_fn] at h
      have hsq_inc : ∀ (a b : Fin n), a ≠ b → x a = x b → 2 ≤ x a →
          ∑ i : Fin n, (Function.update (Function.update x a (x a + 1)) b (x b - 1) i).toNat ^ 2 =
            ∑ i : Fin n, (x i).toNat ^ 2 + 2 := by
        intro a b hab hEq h2
        let f' := Function.update (Function.update x a (x a + 1)) b (x b - 1)
        have hba : b ∈ (Finset.univ.erase a : Finset (Fin n)) :=
          Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ _ hba]
        rw [← Finset.add_sum_erase _ (fun i => (x i).toNat ^ 2) (Finset.mem_univ a),
          ← Finset.add_sum_erase _ (fun i => (x i).toNat ^ 2) hba]
        have hrest : ∑ i ∈ (Finset.univ.erase a).erase b, (f' i).toNat ^ 2 =
            ∑ i ∈ (Finset.univ.erase a).erase b, (x i).toNat ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          have hib : i ≠ b := Finset.ne_of_mem_erase hi
          have hia : i ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
          simp [f', Function.update_of_ne hib, Function.update_of_ne hia]
        rw [hrest]
        have hfa : (f' a).toNat = (x a).toNat + 1 := by
          simp only [f', Function.update_of_ne hab, Function.update_self]; omega
        have hfb : (f' b).toNat + 1 = (x b).toNat := by
          simp only [f', Function.update_self]; omega
        have hxq : (x a).toNat = (x b).toNat := by omega
        have hpos : 1 ≤ (x b).toNat := by omega
        zify [hpos] at hfa hfb hxq ⊢
        nlinarith
      have hsq₁ : ∑ i : Fin n, (x₁ i).toNat ^ 2 = ∑ i : Fin n, (x i).toNat ^ 2 + 2 :=
        hsq_inc u v huv hxeq hx2
      have hsq₂ : ∑ i : Fin n, (x₂ i).toNat ^ 2 = ∑ i : Fin n, (x i).toNat ^ 2 + 2 := by
        have h := hsq_inc v u huv.symm hxeq.symm (by omega)
        have heq_fn : Function.update (Function.update x v (x v + 1)) u (x u - 1) = x₂ := by
          ext i
          by_cases hiv : i = v
          · subst hiv; simp [x₂, Function.update_of_ne huv.symm]
          · by_cases hiu : i = u
            · subst hiu; simp [x₂, Function.update_of_ne huv]
            · simp [x₂, Function.update_of_ne hiv, Function.update_of_ne hiu]
        rwa [heq_fn] at h
      have hd_pos : 1 ≤ d := by omega
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd_pos
      have hm₁ := inPF_mem_convexHull_aux n d' x₁ hx₁ (by omega)
      have hm₂ := inPF_mem_convexHull_aux n d' x₂ hx₂ (by omega)
      have hcomb : (fun i => (x i : ℝ)) =
          (1 / 2 : ℝ) • (fun i => (x₁ i : ℝ)) + (1 / 2 : ℝ) • (fun i => (x₂ i : ℝ)) := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x₁, x₂]
        by_cases hiv : i = v
        · subst hiv; simp [Function.update_of_ne huv.symm]; ring
        · by_cases hiu : i = u
          · subst hiu; simp [Function.update_of_ne huv]; ring
          · simp [Function.update_of_ne hiv, Function.update_of_ne hiu]; ring
      rw [hcomb]
      exact convex_convexHull ℝ _ hm₁ hm₂ (by norm_num) (by norm_num) (by norm_num)
    · push_neg at hex
      apply subset_convexHull ℝ
      refine ⟨fun i => (x i).toNat, ?_, ?_⟩
      · refine ⟨fun i => by dsimp only; have := hx.1 i; omega, fun j hj1 hjn => ?_⟩
        have hcomp : (Finset.univ.filter fun i : Fin n => (x i).toNat ≤ j).card +
            (Finset.univ.filter fun i : Fin n => j < (x i).toNat).card = n := by
          have : (Finset.univ.filter fun i : Fin n => j < (x i).toNat) =
              Finset.univ.filter fun i : Fin n => ¬ (x i).toNat ≤ j := by
            ext i; simp [not_le]
          rw [this, Finset.card_filter_add_card_filter_not, Finset.card_fin]
        have hinj : Set.InjOn (fun i : Fin n => (x i).toNat)
            (Finset.univ.filter fun i : Fin n => j < (x i).toNat : Set (Fin n)) := by
          intro a ha b hb hab
          dsimp only at hab
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          by_contra hne
          have h1 := hx.1 a
          have h2 := hx.1 b
          have hxeq : x a = x b := by omega
          have hlt := hex a b hne hxeq
          omega
        have hmaps : Set.MapsTo (fun i : Fin n => (x i).toNat)
            (Finset.univ.filter fun i : Fin n => j < (x i).toNat : Set (Fin n))
            (Finset.Ioc j n : Set ℕ) := by
          intro i hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_Ioc] at hi ⊢
          exact ⟨hi, hle i⟩
        have hcard_gt : (Finset.univ.filter fun i : Fin n => j < (x i).toNat).card ≤ n - j := by
          calc (Finset.univ.filter fun i : Fin n => j < (x i).toNat).card
              ≤ (Finset.Ioc j n).card := Finset.card_le_card_of_injOn _ hmaps hinj
            _ = n - j := Nat.card_Ioc j n
        dsimp only
        omega
      · ext i
        have := hx.1 i
        have : ((x i).toNat : ℤ) = x i := by omega
        exact_mod_cast this.symm

lemma a_eq_ncard_inPF (n : ℕ) : a n = Set.ncard {x : Fin n → ℤ | InPF n x} := by
  unfold a
  congr 1
  ext x
  exact ⟨convexHull_subset_inPF n x, fun hx => inPF_mem_convexHull_aux n (n ^ 3 + 1) x hx (by omega)⟩

/-! ### Part 1.2: `LSet` and `CSet` for multigraphs with loops -/

/-- Set of partial-orientation indegree vectors of a list of `Sym2 V` edges. -/
def LSet {V : Type*} [Fintype V] [DecidableEq V] : List (Sym2 V) → Finset (V → ℕ)
  | [] => {0}
  | e :: es =>
    let prev := LSet es
    prev ∪ (Finset.univ.filter (· ∈ e)).biUnion (fun v => prev.image (fun x => x + Pi.single v 1))

/-- Edge assigned to each element of `V ⊕ Fin E.length` (base loops plus list edges). -/
def edgeOf {V : Type*} (E : List (Sym2 V)) : V ⊕ Fin E.length → Sym2 V
  | Sum.inl v => s(v, v)
  | Sum.inr j => E.get j

/-- A subset `H` of size `|V|` is choosable if there is an injective vertex choice `c x ∈ edgeOf E x`. -/
def IsChoosable {V : Type*} [Fintype V] (E : List (Sym2 V))
    (H : Finset (V ⊕ Fin E.length)) : Prop :=
  H.card = Fintype.card V ∧
    ∃ c : V ⊕ Fin E.length → V,
      (∀ x ∈ H, c x ∈ edgeOf E x) ∧ Set.InjOn c (H : Set (V ⊕ Fin E.length))

/-- The finset of all choosable subsets of size `|V|` for `E`. -/
noncomputable def CSet {V : Type*} [Fintype V] [DecidableEq V] (E : List (Sym2 V)) :
    Finset (Finset (V ⊕ Fin E.length)) :=
  @Finset.filter _ (IsChoosable E) (Classical.decPred _) Finset.univ

lemma mem_LSet_iff {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (E : List (Sym2 V)) (x : V → ℕ),
      x ∈ LSet E ↔
        ∃ assign : Fin E.length → Option V,
          (∀ j, ∀ u, assign j = some u → u ∈ E.get j) ∧
          x = ∑ j : Fin E.length, match assign j with | none => 0 | some u => Pi.single u 1
  | [], x => by
    simp only [LSet, Finset.mem_singleton, List.length_nil]
    constructor
    · rintro rfl
      exact ⟨Fin.elim0, fun j => j.elim0, by simp⟩
    · rintro ⟨_, _, rfl⟩
      simp
  | e :: es, x => by
    simp only [LSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_image]
    constructor
    · rintro (hx | ⟨v, hv, y, hy, rfl⟩)
      · obtain ⟨assign, hvalid, rfl⟩ := (mem_LSet_iff es x).mp hx
        refine ⟨Fin.cons none assign, fun j u hu => ?_, ?_⟩
        · refine Fin.cases ?_ ?_ j u hu
          · intro u hu; simp at hu
          · intro j u hu; exact hvalid j u hu
        · simp only [List.length_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_add]
      · obtain ⟨assign, hvalid, rfl⟩ := (mem_LSet_iff es y).mp hy
        refine ⟨Fin.cons (some v) assign, fun j u hu => ?_, ?_⟩
        · refine Fin.cases ?_ ?_ j u hu
          · intro u hu; simp only [Fin.cons_zero, Option.some.injEq] at hu; subst hu; exact hv
          · intro j u hu; exact hvalid j u hu
        · simp only [List.length_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_comm]
    · rintro ⟨assign, hvalid, rfl⟩
      simp only [List.length_cons, Fin.sum_univ_succ]
      cases h0 : assign 0 with
      | none =>
        left
        rw [mem_LSet_iff es]
        exact ⟨fun j => assign j.succ, fun j u hu => hvalid j.succ u hu, by simp⟩
      | some v =>
        right
        refine ⟨v, hvalid 0 v h0,
          ∑ j : Fin es.length, match assign j.succ with | none => 0 | some u => Pi.single u 1,
          ?_, by simp [add_comm]⟩
        rw [mem_LSet_iff es]
        exact ⟨fun j => assign j.succ, fun j u hu => hvalid j.succ u hu, rfl⟩

lemma LSet_downward {V : Type*} [Fintype V] [DecidableEq V] (E : List (Sym2 V))
    {x : V → ℕ} (hx : x ∈ LSet E) {v : V} (hv : 0 < x v) :
    Function.update x v (x v - 1) ∈ LSet E := by
  obtain ⟨assign, hvalid, rfl⟩ := (mem_LSet_iff E x).mp hx
  have hex : ∃ j : Fin E.length, assign j = some v := by
    by_contra hno
    push_neg at hno
    have hzero : (∑ j : Fin E.length,
        match assign j with | none => (0 : V → ℕ) | some u => Pi.single u 1) v = 0 := by
      rw [Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro j _
      cases h : assign j with
      | none => simp
      | some u =>
        have huv : u ≠ v := fun heq => hno j (heq ▸ h)
        simp [Pi.single_apply, huv.symm]
    omega
  obtain ⟨j₀, hj₀⟩ := hex
  rw [mem_LSet_iff E]
  refine ⟨Function.update assign j₀ none, fun j u hu => ?_, ?_⟩
  · by_cases hjj : j = j₀
    · subst hjj; simp at hu
    · rw [Function.update_of_ne hjj] at hu
      exact hvalid j u hu
  · ext w
    symm
    rw [Finset.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hrest : ∑ j ∈ Finset.univ.erase j₀,
        (match Function.update assign j₀ none j with
          | none => (0 : V → ℕ) | some u => Pi.single u 1) w =
        ∑ j ∈ Finset.univ.erase j₀,
        (match assign j with | none => (0 : V → ℕ) | some u => Pi.single u 1) w := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest]
    simp only [Function.update_self, Pi.zero_apply, zero_add]
    have horig : (∑ j : Fin E.length,
        match assign j with | none => (0 : V → ℕ) | some u => Pi.single u 1) w =
        (Pi.single v 1 : V → ℕ) w + ∑ j ∈ Finset.univ.erase j₀,
          (match assign j with | none => (0 : V → ℕ) | some u => Pi.single u 1) w := by
      rw [Finset.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      simp only [hj₀]
    by_cases hwv : w = v
    · subst hwv
      rw [Function.update_self, horig]
      simp [Pi.single_apply]
    · rw [Function.update_of_ne hwv, horig]
      simp [Pi.single_apply, hwv]

set_option maxHeartbeats 400000 in
/-- Exchange property for `LSet`: stepping `x u` up by `1` while keeping all coordinates outside
`{u, v}` fixed and decreasing `x v` by at most `1`. -/
lemma LSet_exchange {V : Type*} [Fintype V] [DecidableEq V] (E : List (Sym2 V))
    {u v : V} (huv : u ≠ v) {x z : V → ℕ} (hx : x ∈ LSet E) (hz : z ∈ LSet E)
    (hrest : ∀ w, w ≠ u → w ≠ v → x w = z w) (hlt : x u < z u) :
    ∃ x' ∈ LSet E, (∀ w, w ≠ u → w ≠ v → x' w = x w) ∧ x' u = x u + 1 ∧ x v ≤ x' v + 1 := by
  obtain ⟨a₁, hv₁, rfl⟩ := (mem_LSet_iff E x).mp hx
  obtain ⟨a₂, hv₂, rfl⟩ := (mem_LSet_iff E z).mp hz
  let step : Option V → Option V → Prop := fun p q => ∃ j : Fin E.length, a₁ j = p ∧ a₂ j = q
  let R : Finset (Option V) :=
    @Finset.filter _ (fun p => Relation.ReflTransGen step p (some u)) (Classical.decPred _) Finset.univ
  have hmemR : ∀ p, p ∈ R ↔ Relation.ReflTransGen step p (some u) := by
    intro p; simp [R]
  have huR : some u ∈ R := (hmemR _).mpr Relation.ReflTransGen.refl
  have hclosed : ∀ j : Fin E.length, a₂ j ∈ R → a₁ j ∈ R := by
    intro j hj
    rw [hmemR] at hj ⊢
    exact Relation.ReflTransGen.head ⟨j, rfl, rfl⟩ hj
  have hcnt : ∀ (a : Fin E.length → Option V) (w : V),
      (∑ j : Fin E.length, match a j with | none => (0 : V → ℕ) | some t => Pi.single t 1) w =
        (Finset.univ.filter (fun j => a j = some w)).card := by
    intro a w
    rw [Finset.sum_apply, Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    cases h : a j with
    | none => simp
    | some t =>
      by_cases htw : t = w
      · subst htw; simp [Pi.single_apply]
      · simp [Pi.single_apply, Ne.symm htw, htw]
  have hcard_le : (Finset.univ.filter fun j => a₂ j ∈ R).card ≤
      (Finset.univ.filter fun j => a₁ j ∈ R).card :=
    Finset.card_le_card fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hclosed j hj
  have hex_src : none ∈ R ∨ some v ∈ R := by
    by_contra hno
    push_neg at hno
    have hsum_eq : ∀ (a : Fin E.length → Option V),
        (Finset.univ.filter fun j => a j ∈ R).card =
          ∑ p ∈ R, (Finset.univ.filter fun j => a j = p).card := by
      intro a
      rw [← Finset.card_biUnion]
      · congr 1; ext j; simp
      · intro p _ q _ hpq
        exact Finset.disjoint_left.mpr fun j hj₁ hj₂ =>
          hpq ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
    have h1 := hsum_eq a₁
    have h2 := hsum_eq a₂
    have hlt_sum : ∑ p ∈ R, (Finset.univ.filter fun j => a₁ j = p).card <
        ∑ p ∈ R, (Finset.univ.filter fun j => a₂ j = p).card := by
      apply Finset.sum_lt_sum
      · intro p hp
        cases p with
        | none => exact absurd hp hno.1
        | some w =>
          rw [← hcnt a₁ w, ← hcnt a₂ w]
          by_cases hwu : w = u
          · subst hwu; exact le_of_lt hlt
          · by_cases hwv : w = v
            · subst hwv; exact absurd hp hno.2
            · exact le_of_eq (hrest w hwu hwv)
      · refine ⟨some u, huR, ?_⟩
        rw [← hcnt a₁ u, ← hcnt a₂ u]
        exact hlt
    omega
  -- Extract a shortest path from `{none, some v}` to `some u`
  let IsPath (L : List (Option V)) : Prop :=
    ∃ hne : 0 < L.length, (L[0]'hne = none ∨ L[0]'hne = some v) ∧
      L[L.length - 1]'(by omega) = some u ∧
      ∀ (idx : ℕ) (hidx : idx + 1 < L.length), step (L[idx]'(by omega)) (L[idx + 1]'hidx)
  have hex_path : ∃ L : List (Option V), IsPath L := by
    have hfrom : ∀ p, Relation.ReflTransGen step p (some u) →
        ∃ (L : List (Option V)) (hne : 0 < L.length),
          L[0]'hne = p ∧ L[L.length - 1]'(by omega) = some u ∧
          ∀ (idx : ℕ) (hidx : idx + 1 < L.length), step (L[idx]'(by omega)) (L[idx + 1]'hidx) := by
      intro p hp
      induction hp using Relation.ReflTransGen.head_induction_on with
      | refl =>
        refine ⟨[some u], by simp, rfl, rfl, fun idx hidx => by simp at hidx⟩
      | @head a b hstep _ ih =>
        obtain ⟨L, hne, hhead, hlast, hchain⟩ := ih
        refine ⟨a :: L, by simp, rfl, ?_, fun idx hidx => ?_⟩
        · have hlen : (a :: L).length - 1 = (L.length - 1) + 1 := by simp; omega
          have hget : (a :: L)[(a :: L).length - 1]'(by simp) = L[L.length - 1]'(by omega) := by
            simp only [hlen, List.getElem_cons_succ]
          rw [hget]
          exact hlast
        · cases idx with
          | zero =>
            simp only [List.getElem_cons_zero, Nat.zero_add, List.getElem_cons_succ]
            rwa [hhead]
          | succ idx' =>
            simp only [List.getElem_cons_succ]
            exact hchain idx' (by simpa using hidx)
    rcases hex_src with hn | hv
    · obtain ⟨L, hne, hh, hl, hc⟩ := hfrom none ((hmemR _).mp hn)
      exact ⟨L, hne, Or.inl hh, hl, hc⟩
    · obtain ⟨L, hne, hh, hl, hc⟩ := hfrom (some v) ((hmemR _).mp hv)
      exact ⟨L, hne, Or.inr hh, hl, hc⟩
  -- Take a minimal-length such path; it is Nodup
  let P (k : ℕ) : Prop := ∃ L : List (Option V), L.length = k ∧ IsPath L
  have hPex : ∃ k, P k := by
    obtain ⟨L, hL⟩ := hex_path
    exact ⟨L.length, L, rfl, hL⟩
  classical
  obtain ⟨L, hlen, hne, hhead, hlast, hchain⟩ := Nat.find_spec hPex
  have hmin : ∀ L' : List (Option V), IsPath L' → L.length ≤ L'.length := by
    intro L' hL'
    rw [hlen]
    exact Nat.find_min' hPex ⟨L', rfl, hL'⟩
  have hnodup : ∀ (i j : Fin L.length), L[i.1] = L[j.1] → i = j := by
    intro i j hij
    by_contra hne_ij
    wlog hlt_ij : i.1 < j.1 generalizing i j
    · exact this j i hij.symm (Ne.symm hne_ij) (by omega)
    let L' := L.take i.1 ++ L.drop j.1
    have hlen' : L'.length = i.1 + (L.length - j.1) := by
      simp only [L', List.length_append, List.length_take, List.length_drop]
      omega
    have hne' : 0 < L'.length := by omega
    have htake_len : (L.take i.1).length = i.1 := by simp [Nat.le_of_lt i.2]
    have hh' : L'[0]'hne' = L[0]'hne := by
      by_cases hi0 : i.1 = 0
      · simp only [L', hi0, List.take_zero, List.nil_append, List.getElem_drop, add_zero]
        have : L[j.1] = L[0]'hne := by simpa [hi0] using hij.symm
        exact this
      · have h0 : 0 < (L.take i.1).length := by omega
        simp only [L', List.getElem_append_left h0, List.getElem_take]
    have hl' : L'[L'.length - 1]'(by omega) = L[L.length - 1]'(by omega) := by
      have hge : ¬ (L'.length - 1 < (L.take i.1).length) := by omega
      simp only [L', List.getElem_append_right (not_lt.mp hge), List.getElem_drop, htake_len]
      congr 1
      simp only [List.length_append, List.length_take, List.length_drop]
      omega
    have hc' : ∀ (idx : ℕ) (hidx : idx + 1 < L'.length),
        step (L'[idx]'(by omega)) (L'[idx + 1]'hidx) := by
      intro idx hidx
      by_cases h1 : idx + 1 < i.1
      · have hi1 : idx < (L.take i.1).length := by omega
        have hi2 : idx + 1 < (L.take i.1).length := by omega
        simp only [L', List.getElem_append_left hi1, List.getElem_append_left hi2, List.getElem_take]
        exact hchain idx (by omega)
      · by_cases h2 : idx < i.1
        · have heq_idx : idx + 1 = i.1 := by omega
          have hi1 : idx < (L.take i.1).length := by omega
          have hi2 : ¬ idx + 1 < (L.take i.1).length := by omega
          simp only [L', List.getElem_append_left hi1, List.getElem_append_right (not_lt.mp hi2),
            List.getElem_take, List.getElem_drop, htake_len]
          have hsub : idx + 1 - i.1 = 0 := by omega
          simp only [hsub, add_zero]
          have hget_j : L[j.1] = L[idx + 1]'(by omega) := by simpa [heq_idx] using hij.symm
          rw [hget_j]
          exact hchain idx (by omega)
        · have hi1 : ¬ idx < (L.take i.1).length := by omega
          have hi2 : ¬ idx + 1 < (L.take i.1).length := by omega
          simp only [L', List.getElem_append_right (not_lt.mp hi1),
            List.getElem_append_right (not_lt.mp hi2), List.getElem_drop, htake_len]
          have hstep_orig := hchain (j.1 + (idx - i.1)) (by omega)
          have hadd : j.1 + (idx + 1 - i.1) = j.1 + (idx - i.1) + 1 := by omega
          simpa [hadd] using hstep_orig
    have hle_len := hmin L' ⟨hne', hh' ▸ hhead, hl' ▸ hlast, hc'⟩
    omega
  -- Choose one edge `eIdx r : Fin E.length` for each step `r : Fin (L.length - 1)`
  have hlen2 : 2 ≤ L.length := by
    by_contra hlt2
    have hlen1 : L.length - 1 = 0 := by omega
    have h0 : L[0]'hne = some u := by simpa [hlen1] using hlast
    rcases hhead with h | h
    · rw [h] at h0; simp at h0
    · rw [h] at h0; exact huv (Option.some.inj h0).symm
  have hstep_get : ∀ r : Fin (L.length - 1),
      ∃ j : Fin E.length, a₁ j = L[r.1]'(by omega) ∧ a₂ j = L[r.1 + 1]'(by omega) :=
    fun r => hchain r.1 (by omega)
  choose eIdx he₁ he₂ using hstep_get
  have heInj : Function.Injective eIdx := by
    intro r₁ r₂ heq
    have h1 : L[r₁.1]'(by omega) = L[r₂.1]'(by omega) := by rw [← he₁ r₁, ← he₁ r₂, heq]
    have hfin := hnodup ⟨r₁.1, by omega⟩ ⟨r₂.1, by omega⟩ h1
    exact Fin.ext (Fin.mk.inj hfin)
  let flipped : Finset (Fin E.length) := Finset.univ.image eIdx
  let a' : Fin E.length → Option V := fun j => if j ∈ flipped then a₂ j else a₁ j
  have hv' : ∀ j u', a' j = some u' → u' ∈ E.get j := by
    intro j u' hu'
    simp only [a'] at hu'
    split_ifs at hu' with hj
    · exact hv₂ j u' hu'
    · exact hv₁ j u' hu'
  refine ⟨∑ j : Fin E.length, match a' j with | none => 0 | some t => Pi.single t 1,
    (mem_LSet_iff E _).mpr ⟨a', hv', rfl⟩, ?_⟩
  -- Compare counts for every vertex `w : V`
  have hlen_lt : L.length - 1 < L.length := Nat.sub_lt hne Nat.one_pos
  have hdiff : ∀ w : V,
      ((∑ j : Fin E.length, match a' j with | none => (0 : V → ℕ) | some t => Pi.single t 1) w : ℤ) -
      ((∑ j : Fin E.length, match a₁ j with | none => (0 : V → ℕ) | some t => Pi.single t 1) w : ℤ) =
        (if L[L.length - 1]'hlen_lt = some w then 1 else 0) -
        (if L[0]'hne = some w then 1 else 0) := by
    intro w
    rw [hcnt a' w, hcnt a₁ w]
    -- Split by `j ∈ flipped` vs `j ∉ flipped`
    have hsplit : ∀ (a : Fin E.length → Option V),
        (Finset.univ.filter fun j => a j = some w).card =
          (flipped.filter fun j => a j = some w).card +
          ((Finset.univ \ flipped).filter fun j => a j = some w).card := by
      intro a
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff,
          Finset.mem_univ, true_and]; tauto
      · exact Finset.disjoint_left.mpr fun j h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
    rw [hsplit a', hsplit a₁]
    have hout : ((Finset.univ \ flipped).filter fun j => a' j = some w) =
        ((Finset.univ \ flipped).filter fun j => a₁ j = some w) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨hj, h⟩ <;> exact ⟨hj, by simpa [a', hj] using h⟩
    rw [hout]
    have hin : (flipped.filter fun j => a' j = some w) =
        (flipped.filter fun j => a₂ j = some w) := by
      ext j
      simp only [Finset.mem_filter]
      constructor <;> rintro ⟨hj, h⟩ <;> exact ⟨hj, by simpa [a', hj] using h⟩
    rw [hin]
    -- Relate `flipped.filter` to `Fin (L.length - 1)`
    have hmap : ∀ (b : Fin E.length → Option V),
        (flipped.filter fun j => b j = some w).card =
          (Finset.univ.filter fun r : Fin (L.length - 1) => b (eIdx r) = some w).card := by
      intro b
      symm
      apply Finset.card_bij (fun r _ => eIdx r)
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipped, Finset.mem_image] at hr ⊢
        exact ⟨⟨r, rfl⟩, hr⟩
      · intro r₁ _ r₂ _ h; exact heInj h
      · intro j hj
        rw [Finset.mem_filter] at hj
        obtain ⟨hj_img, hbj⟩ := hj
        rw [Finset.mem_image] at hj_img
        obtain ⟨r, _, rfl⟩ := hj_img
        exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hbj⟩, rfl⟩
    rw [hmap a₂, hmap a₁]
    -- Telescope using `Finset.sum_range_sub`!
    let ind (k : ℕ) : ℤ := if L[k]? = some (some w) then 1 else 0
    have hsum_eq' : ∀ (b : Fin E.length → Option V) (shift : ℕ) (hshift : shift ≤ 1),
        (∀ r : Fin (L.length - 1), b (eIdx r) = L[r.1 + shift]'(by omega)) →
        ((Finset.univ.filter fun r : Fin (L.length - 1) => b (eIdx r) = some w).card : ℤ) =
          ∑ r ∈ Finset.range (L.length - 1), ind (r + shift) := by
      intro b shift hshift hb
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
      rw [← Fin.sum_univ_eq_sum_range (fun r => ind (r + shift))]
      apply Finset.sum_congr rfl
      intro r _
      simp only [ind, hb r, List.getElem?_eq_getElem (by omega : r.1 + shift < L.length),
        Option.some.injEq]
      split_ifs <;> simp
    have h1 := hsum_eq' a₁ 0 (Nat.zero_le 1) (fun r => by simpa using he₁ r)
    have h2 := hsum_eq' a₂ 1 le_rfl (fun r => he₂ r)
    have htele := Finset.sum_range_sub ind (L.length - 1)
    have hind_last : ind (L.length - 1) = if L[L.length - 1]'hlen_lt = some w then 1 else 0 :=
      ite_congr (by rw [List.getElem?_eq_getElem hlen_lt, Option.some.injEq]) (fun _ => rfl) (fun _ => rfl)
    have hind_zero : ind 0 = if L[0]'hne = some w then 1 else 0 :=
      ite_congr (by rw [List.getElem?_eq_getElem hne, Option.some.injEq]) (fun _ => rfl) (fun _ => rfl)
    rw [Finset.sum_sub_distrib] at htele
    have h1' : (∑ r ∈ Finset.range (L.length - 1), ind (r + 0)) =
        ∑ r ∈ Finset.range (L.length - 1), ind r :=
      Finset.sum_congr rfl fun r _ => by rw [Nat.add_zero]
    rw [h1'] at h1
    push_cast
    linarith
  refine ⟨fun w hwu hwv => ?_, ?_, ?_⟩
  · have h := hdiff w
    have h1 : L[L.length - 1]'(by omega) ≠ some w := by rw [hlast]; simp [Ne.symm hwu]
    have h2 : L[0]'hne ≠ some w := by
      rcases hhead with hh | hh
      · rw [hh]; simp
      · rw [hh]; simp [Ne.symm hwv]
    simp only [h1, h2, ↓reduceIte, sub_self] at h
    omega
  · have h := hdiff u
    have h2 : L[0]'hne ≠ some u := by
      rcases hhead with hh | hh
      · rw [hh]; simp
      · rw [hh]; simp [Ne.symm huv]
    simp only [hlast, h2, ↓reduceIte, sub_zero] at h
    omega
  · have h := hdiff v
    have h1 : L[L.length - 1]'hlen_lt ≠ some v :=
      fun heq => huv (Option.some.inj (hlast.symm.trans heq))
    rw [if_neg h1, zero_sub] at h
    rcases hhead with hh | hh
    · have h2 : L[0]'hne ≠ some v := fun heq => by rw [hh] at heq; simp at heq
      rw [if_neg h2, neg_zero] at h
      have heq : (∑ j : Fin E.length, match a' j with | none => (0 : V → ℕ) | some t => Pi.single t 1) v =
          (∑ j : Fin E.length, match a₁ j with | none => (0 : V → ℕ) | some t => Pi.single t 1) v := by
        exact_mod_cast sub_eq_zero.mp h
      omega
    · rw [if_pos hh] at h
      have heq : ((∑ j : Fin E.length, match a₁ j with | none => (0 : V → ℕ) | some t => Pi.single t 1) v : ℤ) =
          ((∑ j : Fin E.length, match a' j with | none => (0 : V → ℕ) | some t => Pi.single t 1) v : ℤ) + 1 := by
        linarith
      have hnat : (∑ j : Fin E.length, match a₁ j with | none => (0 : V → ℕ) | some t => Pi.single t 1) v =
          (∑ j : Fin E.length, match a' j with | none => (0 : V → ℕ) | some t => Pi.single t 1) v + 1 := by
        exact_mod_cast heq
      omega

/-! ### Part 1.3: Deletion-contraction for `LSet` and `CSet` -/

lemma card_subtype_ne {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {w : V // w ≠ v} + 1 = Fintype.card V := by
  have h : Fintype.card {w : V // w ≠ v} = (Finset.univ.erase v).card := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    exact ⟨fun ⟨w, hw⟩ => ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩⟩,
      fun ⟨w, hw⟩ => ⟨w, (Finset.mem_erase.mp hw).1⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

/-- Delete vertex `v` from an edge: drop loops at `v`, turn `s(u, v)` into `s(u, u)`. -/
def delVertEdge {V : Type*} [DecidableEq V] (v : V) :
    Sym2 V → Option (Sym2 {w : V // w ≠ v}) :=
  Sym2.lift ⟨fun a b =>
    if ha : a = v then
      if hb : b = v then none else some s(⟨b, hb⟩, ⟨b, hb⟩)
    else
      if hb : b = v then some s(⟨a, ha⟩, ⟨a, ha⟩) else some s(⟨a, ha⟩, ⟨b, hb⟩), by
    intro a b
    by_cases ha : a = v <;> by_cases hb : b = v <;> simp [ha, hb, Sym2.eq_swap]⟩

/-- Delete vertex `v` from a list of edges. -/
def delVert {V : Type*} [DecidableEq V] (v : V) (E : List (Sym2 V)) :
    List (Sym2 {w : V // w ≠ v}) :=
  E.filterMap (delVertEdge v)

/-- Contraction map merging `v` into `u`. -/
def conMap {V : Type*} [DecidableEq V] (u v : V) (huv : u ≠ v) (w : V) : {t : V // t ≠ v} :=
  if h : w = v then ⟨u, huv⟩ else ⟨w, h⟩

/-- Contract edge `s(u, v)` in `E`: map edges by `conMap` and add one extra loop at `u`. -/
def conEdge {V : Type*} [DecidableEq V] (u v : V) (huv : u ≠ v) (E : List (Sym2 V)) :
    List (Sym2 {t : V // t ≠ v}) :=
  s(⟨u, huv⟩, ⟨u, huv⟩) :: E.map (Sym2.map (conMap u v huv))

lemma mem_delVertEdge_iff {V : Type*} [DecidableEq V] (v : V) (e : Sym2 V)
    (e' : Sym2 {w : V // w ≠ v}) (he' : delVertEdge v e = some e') (w : {w : V // w ≠ v}) :
    w ∈ e' ↔ w.1 ∈ e := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [delVertEdge, Sym2.lift_mk] at he'
    by_cases ha : a = v <;> by_cases hb : b = v
    · simp [ha, hb] at he'
    · simp only [ha, hb, ↓reduceDIte, Option.some.injEq] at he'
      subst he'
      simp only [Sym2.mem_iff, or_self, Subtype.ext_iff, ha, w.2, false_or]
    · simp only [ha, hb, ↓reduceDIte, Option.some.injEq] at he'
      subst he'
      simp only [Sym2.mem_iff, or_self, Subtype.ext_iff, hb, w.2, or_false]
    · simp only [ha, hb, ↓reduceDIte, Option.some.injEq] at he'
      subst he'
      simp only [Sym2.mem_iff, Subtype.ext_iff]

lemma delVertEdge_eq_none_iff {V : Type*} [DecidableEq V] (v : V) (e : Sym2 V) :
    delVertEdge v e = none ↔ e = s(v, v) := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [delVertEdge, Sym2.lift_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
    by_cases ha : a = v <;> by_cases hb : b = v <;> simp [ha, hb]

lemma mem_LSet_delVert_iff {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    ∀ (E : List (Sym2 V)) (y : {w : V // w ≠ v} → ℕ),
      y ∈ LSet (delVert v E) ↔ ∃ x ∈ LSet E, ∀ w : {w : V // w ≠ v}, x w.1 = y w
  | [], y => by
    simp only [delVert, List.filterMap_nil, LSet, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨0, rfl, fun _ => rfl⟩
    · rintro ⟨x, rfl, h⟩; ext w; exact (h w).symm
  | e :: es, y => by
    simp only [delVert, List.filterMap_cons]
    cases he : delVertEdge v e with
    | none =>
      have hev : e = s(v, v) := (delVertEdge_eq_none_iff v e).mp he
      subst hev
      change y ∈ LSet (delVert v es) ↔ _
      rw [mem_LSet_delVert_iff v es y]
      constructor
      · rintro ⟨x, hx, hxy⟩
        exact ⟨x, Finset.mem_union_left _ hx, hxy⟩
      · rintro ⟨x, hx, hxy⟩
        simp only [LSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_image] at hx
        rcases hx with hx | ⟨u, hu, x₀, hx₀, rfl⟩
        · exact ⟨x, hx, hxy⟩
        · have huv : u = v := by simpa using hu
          subst huv
          refine ⟨x₀, hx₀, fun w => ?_⟩
          have h1 := hxy w
          simp [Pi.single_apply, w.2] at h1
          exact h1
    | some e' =>
      simp only [LSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_image]
      constructor
      · rintro (hy | ⟨u, hu, y₀, hy₀, rfl⟩)
        · obtain ⟨x, hx, hxy⟩ := (mem_LSet_delVert_iff v es y).mp hy
          exact ⟨x, Or.inl hx, hxy⟩
        · obtain ⟨x₀, hx₀, hxy₀⟩ := (mem_LSet_delVert_iff v es y₀).mp hy₀
          refine ⟨x₀ + Pi.single u.1 1, Or.inr ⟨u.1, (mem_delVertEdge_iff v e e' he u).mp hu,
            x₀, hx₀, rfl⟩, fun w => ?_⟩
          simp only [Pi.add_apply, Pi.single_apply, hxy₀ w]
          by_cases hwu : w = u
          · subst hwu; simp
          · have : w.1 ≠ u.1 := fun h => hwu (Subtype.ext h)
            simp [hwu, this]
      · rintro ⟨x, (hx | ⟨u, hu, x₀, hx₀, rfl⟩), hxy⟩
        · exact Or.inl ((mem_LSet_delVert_iff v es y).mpr ⟨x, hx, hxy⟩)
        · by_cases huv : u = v
          · left
            change y ∈ LSet (delVert v es)
            rw [mem_LSet_delVert_iff v es y]
            refine ⟨x₀, hx₀, fun w => ?_⟩
            have h1 := hxy w
            rw [huv] at h1
            simp [Pi.single_apply, w.2] at h1
            exact h1
          · right
            refine ⟨⟨u, huv⟩, (mem_delVertEdge_iff v e e' he ⟨u, huv⟩).mpr hu,
              fun w => x₀ w.1, (mem_LSet_delVert_iff v es _).mpr ⟨x₀, hx₀, fun _ => rfl⟩, ?_⟩
            ext w
            have h1 := hxy w
            simp only [Pi.add_apply, Pi.single_apply] at h1 ⊢
            by_cases hwu : w = ⟨u, huv⟩
            · subst hwu; simp at h1 ⊢; exact h1
            · have : w.1 ≠ u := fun h => hwu (Subtype.ext h)
              simp [hwu, this] at h1 ⊢; exact h1

lemma LSet_downward_iter {V : Type*} [Fintype V] [DecidableEq V] (E : List (Sym2 V))
    {x : V → ℕ} (hx : x ∈ LSet E) {v : V} {k : ℕ} (hk : k ≤ x v) :
    Function.update x v k ∈ LSet E := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  induction d generalizing x with
  | zero =>
    have : k = x v := by omega
    subst this
    simpa using hx
  | succ d ih =>
    have hv : 0 < x v := by omega
    have hx' := LSet_downward E hx hv
    have h1 := ih hx' (by simp; omega) (by simp; omega)
    simpa [Function.update_idem] using h1

lemma card_LSet_loop {V : Type*} [Fintype V] [DecidableEq V] (v : V) (es : List (Sym2 V)) :
    (LSet (s(v, v) :: es)).card = (LSet es).card + (LSet (delVert v es)).card := by
  have hunion : LSet (s(v, v) :: es) = LSet es ∪ (LSet es).image (fun x => x + Pi.single v 1) := by
    ext x
    simp only [LSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_image, Sym2.mem_iff, or_self]
    constructor
    · rintro (h | ⟨u, rfl, y, hy, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨y, hy, rfl⟩
    · rintro (h | ⟨y, hy, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨v, rfl, y, hy, rfl⟩
  rw [hunion, ← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_self_right]
  congr 1
  apply Finset.card_bij (fun x _ => fun w : {t : V // t ≠ v} => x w.1)
  · intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_image] at hx
    obtain ⟨⟨x₀, hx₀, rfl⟩, _⟩ := hx
    rw [mem_LSet_delVert_iff]
    refine ⟨x₀, hx₀, fun w => ?_⟩
    simp [Pi.single_apply, w.2]
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_sdiff, Finset.mem_image] at hx₁ hx₂
    obtain ⟨⟨y₁, hy₁, rfl⟩, hnot₁⟩ := hx₁
    obtain ⟨⟨y₂, hy₂, rfl⟩, hnot₂⟩ := hx₂
    have hrest : ∀ w ≠ v, y₁ w = y₂ w := by
      intro w hw
      have h := congrFun heq ⟨w, hw⟩
      simpa [Pi.single_apply, hw] using h
    have hv_eq : y₁ v = y₂ v := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmem := LSet_downward_iter es hy₂ (v := v) (k := y₁ v + 1) (by omega)
        have hEq : Function.update y₂ v (y₁ v + 1) = y₁ + Pi.single v 1 := by
          ext w
          by_cases hw : w = v
          · subst hw; simp [Pi.single_apply]
          · simp [Function.update_of_ne hw, Pi.single_apply, hw, hrest w hw]
        rw [hEq] at hmem
        exact hnot₁ hmem
      · have hmem := LSet_downward_iter es hy₁ (v := v) (k := y₂ v + 1) (by omega)
        have hEq : Function.update y₁ v (y₂ v + 1) = y₂ + Pi.single v 1 := by
          ext w
          by_cases hw : w = v
          · subst hw; simp [Pi.single_apply]
          · simp [Function.update_of_ne hw, Pi.single_apply, hw, hrest w hw]
        rw [hEq] at hmem
        exact hnot₂ hmem
    ext w
    by_cases hw : w = v
    · subst hw; simp [Pi.single_apply, hv_eq]
    · simp [Pi.single_apply, hw, hrest w hw]
  · intro y hy
    obtain ⟨x₀, hx₀, hxy₀⟩ := (mem_LSet_delVert_iff v es y).mp hy
    let fiber := (LSet es).filter (fun x => ∀ w : {t : V // t ≠ v}, x w.1 = y w)
    have hne : fiber.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hxy₀⟩⟩
    obtain ⟨xm, hxm, hmax⟩ := fiber.exists_max_image (fun x => x v) hne
    have hxm_mem : xm ∈ LSet es := (Finset.mem_filter.mp hxm).1
    have hxm_eq : ∀ w : {t : V // t ≠ v}, xm w.1 = y w := (Finset.mem_filter.mp hxm).2
    refine ⟨xm + Pi.single v 1, ?_, ?_⟩
    · rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_image.mpr ⟨xm, hxm_mem, rfl⟩, fun hmem => ?_⟩
      have hfib : xm + Pi.single v 1 ∈ fiber := by
        rw [Finset.mem_filter]
        exact ⟨hmem, fun w => by simp [Pi.single_apply, w.2, hxm_eq w]⟩
      have hle := hmax _ hfib
      simp [Pi.single_apply] at hle
    · ext w; simp [Pi.single_apply, w.2, hxm_eq w]

/-- Outer border cardinality of a 2D trapezoid `{(a, b) | a ≤ A ∧ b ≤ B ∧ a + b ≤ M}` equals `M + 2`. -/
lemma card_trapezoid_border (A B M : ℕ) (hAM : A ≤ M) (hBM : B ≤ M) (hMAB : M ≤ A + B)
    (S : Finset (ℕ × ℕ)) (hS : ∀ p : ℕ × ℕ, p ∈ S ↔ p.1 ≤ A ∧ p.2 ≤ B ∧ p.1 + p.2 ≤ M) :
    ((S.image (fun p => (p.1 + 1, p.2)) ∪ S.image (fun p => (p.1, p.2 + 1))) \ S).card = M + 2 := by
  let Bdr := (S.image (fun p => (p.1 + 1, p.2)) ∪ S.image (fun p => (p.1, p.2 + 1))) \ S
  have hmemBdr : ∀ p : ℕ × ℕ, p ∈ Bdr ↔
      (¬ (p.1 ≤ A ∧ p.2 ≤ B ∧ p.1 + p.2 ≤ M)) ∧
      ((1 ≤ p.1 ∧ p.1 - 1 ≤ A ∧ p.2 ≤ B ∧ p.1 - 1 + p.2 ≤ M) ∨
       (1 ≤ p.2 ∧ p.1 ≤ A ∧ p.2 - 1 ≤ B ∧ p.1 + (p.2 - 1) ≤ M)) := by
    intro ⟨a, b⟩
    simp only [Bdr, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, hS, Prod.mk.injEq]
    constructor
    · rintro ⟨(⟨⟨a', b'⟩, h', rfl, rfl⟩ | ⟨⟨a', b'⟩, h', rfl, rfl⟩), hnot⟩
      · exact ⟨hnot, Or.inl ⟨by omega, by omega, h'.2.1, by omega⟩⟩
      · exact ⟨hnot, Or.inr ⟨by omega, h'.1, by omega, by omega⟩⟩
    · rintro ⟨hnot, (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)⟩
      · exact ⟨Or.inl ⟨(a - 1, b), ⟨h2, h3, h4⟩, by omega, rfl⟩, hnot⟩
      · exact ⟨Or.inr ⟨(a, b - 1), ⟨h2, h3, h4⟩, rfl, by omega⟩, hnot⟩
  let f : ℕ → ℕ × ℕ := fun k =>
    if k ≤ M - B then (k, B + 1)
    else if k ≤ A then (k, M + 1 - k)
    else (A + 1, M + 1 - k)
  symm
  rw [← Finset.card_range (M + 2)]
  apply Finset.card_bij (fun k _ => f k)
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [hmemBdr]
    simp only [f]
    split_ifs with h1 h2
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inl ⟨by omega, by omega, by omega, by omega⟩⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_range] at hk₁ hk₂
    simp only [f] at heq
    split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;> omega
  · intro ⟨a, b⟩ hp
    rw [hmemBdr] at hp
    have ha_le : a ≤ A + 1 := by omega
    have hb_le : b ≤ B + 1 := by omega
    have hab_le : a + b ≤ M + 1 := by omega
    by_cases hb : b = B + 1
    · refine ⟨a, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [f, if_pos (by omega : a ≤ M - B), hb]
    · by_cases ha : a = A + 1
      · refine ⟨M + 1 - b, Finset.mem_range.mpr (by omega), ?_⟩
        simp only [f, if_neg (by omega : ¬ M + 1 - b ≤ M - B),
          if_neg (by omega : ¬ M + 1 - b ≤ A), ha]
        exact Prod.ext rfl (by omega)
      · refine ⟨a, Finset.mem_range.mpr (by omega), ?_⟩
        simp only [f, if_neg (by omega : ¬ a ≤ M - B), if_pos (by omega : a ≤ A)]
        exact Prod.ext rfl (by omega)

lemma mem_LSet_conMap_iff {V : Type*} [Fintype V] [DecidableEq V] (u v : V) (huv : u ≠ v) :
    ∀ (E : List (Sym2 V)) (z : {t : V // t ≠ v} → ℕ),
      z ∈ LSet (E.map (Sym2.map (conMap u v huv))) ↔
        ∃ x ∈ LSet E, ∀ w : {t : V // t ≠ v},
          z w = if w.1 = u then x u + x v else x w.1
  | [], z => by
    simp only [List.map_nil, LSet, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨0, rfl, fun w => by split_ifs <;> rfl⟩
    · rintro ⟨x, rfl, h⟩; ext w; simpa using h w
  | e :: es, z => by
    simp only [List.map_cons, LSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro (hz | ⟨t, ht, z₀, hz₀, rfl⟩)
      · obtain ⟨x, hx, hzx⟩ := (mem_LSet_conMap_iff u v huv es z).mp hz
        exact ⟨x, Or.inl hx, hzx⟩
      · obtain ⟨x₀, hx₀, hzx₀⟩ := (mem_LSet_conMap_iff u v huv es z₀).mp hz₀
        rw [Sym2.mem_map] at ht
        obtain ⟨a, ha, hat⟩ := ht
        refine ⟨x₀ + Pi.single a 1, Or.inr ⟨a, ha, x₀, hx₀, rfl⟩, fun w => ?_⟩
        simp only [Pi.add_apply, hzx₀ w]
        by_cases hav : a = v
        · subst hav
          have htu : t = ⟨u, huv⟩ := by simpa [conMap] using hat.symm
          subst htu
          by_cases hwu : w.1 = u
          · have hw_eq : w = ⟨u, huv⟩ := Subtype.ext hwu
            rw [hw_eq, Pi.single_eq_same, Pi.single_eq_of_ne huv, Pi.single_eq_same]
            simp only [↓reduceIte]; ring
          · have hw_ne : w ≠ ⟨u, huv⟩ := fun h => hwu (congrArg Subtype.val h)
            rw [Pi.single_eq_of_ne hw_ne, Pi.single_eq_of_ne w.2]
            simp only [hwu, ↓reduceIte]
        · have hta : t = ⟨a, hav⟩ := by simpa [conMap, hav] using hat.symm
          subst hta
          by_cases hwu : w.1 = u
          · by_cases hau : a = u
            · have hw_eq : w = ⟨a, hav⟩ := Subtype.ext (hwu.trans hau.symm)
              rw [hw_eq, Pi.single_eq_same, ← hau, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hav)]
              simp only [↓reduceIte]; ring
            · have hw_ne : w ≠ ⟨a, hav⟩ := fun h => hau (hwu.symm.trans (congrArg Subtype.val h)).symm
              rw [Pi.single_eq_of_ne hw_ne, Pi.single_eq_of_ne (Ne.symm hau), Pi.single_eq_of_ne (Ne.symm hav)]
              simp only [hwu, ↓reduceIte]; ring
          · by_cases hwa : w.1 = a
            · have hw_eq : w = ⟨a, hav⟩ := Subtype.ext hwa
              have hau : a ≠ u := fun h => hwu (hwa.trans h)
              rw [hw_eq, Pi.single_eq_same]
              simp only [hau, ↓reduceIte, Pi.single_eq_same]
            · have hw_ne : w ≠ ⟨a, hav⟩ := fun h => hwa (congrArg Subtype.val h)
              rw [Pi.single_eq_of_ne hw_ne, Pi.single_eq_of_ne hwa]
              simp only [hwu, ↓reduceIte]
    · rintro ⟨x, (hx | ⟨a, ha, x₀, hx₀, rfl⟩), hzx⟩
      · exact Or.inl ((mem_LSet_conMap_iff u v huv es z).mpr ⟨x, hx, hzx⟩)
      · right
        refine ⟨conMap u v huv a, Sym2.mem_map.mpr ⟨a, ha, rfl⟩,
          fun w => if w.1 = u then x₀ u + x₀ v else x₀ w.1,
          (mem_LSet_conMap_iff u v huv es _).mpr ⟨x₀, hx₀, fun _ => rfl⟩, ?_⟩
        ext w
        rw [hzx w]
        simp only [Pi.add_apply, conMap]
        by_cases hav : a = v
        · subst hav
          simp only [↓reduceDIte]
          by_cases hwu : w.1 = u
          · have hw_eq : w = ⟨u, huv⟩ := Subtype.ext hwu
            rw [hw_eq, Pi.single_eq_same, Pi.single_eq_of_ne huv, Pi.single_eq_same]
            simp only [↓reduceIte]; ring
          · have hw_ne : w ≠ ⟨u, huv⟩ := fun h => hwu (congrArg Subtype.val h)
            rw [Pi.single_eq_of_ne hw_ne, Pi.single_eq_of_ne w.2]
            simp only [hwu, ↓reduceIte]
        · simp only [hav, ↓reduceDIte]
          by_cases hwu : w.1 = u
          · by_cases hau : a = u
            · have hw_eq : w = ⟨a, hav⟩ := Subtype.ext (hwu.trans hau.symm)
              rw [hw_eq, Pi.single_eq_same, ← hau, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hav)]
              simp only [↓reduceIte]; ring
            · have hw_ne : w ≠ ⟨a, hav⟩ := fun h => hau (hwu.symm.trans (congrArg Subtype.val h)).symm
              rw [Pi.single_eq_of_ne hw_ne, Pi.single_eq_of_ne (Ne.symm hau), Pi.single_eq_of_ne (Ne.symm hav)]
              simp only [hwu, ↓reduceIte]; ring
          · by_cases hwa : w.1 = a
            · have hw_eq : w = ⟨a, hav⟩ := Subtype.ext hwa
              have hau : a ≠ u := fun h => hwu (hwa.trans h)
              rw [hw_eq, Pi.single_eq_same]
              simp only [hau, ↓reduceIte, Pi.single_eq_same]
            · have hw_ne : w ≠ ⟨a, hav⟩ := fun h => hwa (congrArg Subtype.val h)
              rw [Pi.single_eq_of_ne hw_ne, Pi.single_eq_of_ne hwa]
              simp only [hwu, ↓reduceIte]

lemma card_LSet_edge {V : Type*} [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v)
    (es : List (Sym2 V)) :
    (LSet (s(u, v) :: es)).card = (LSet es).card + (LSet (conEdge u v huv es)).card := by
  let L' := LSet es
  have hunion : LSet (s(u, v) :: es) =
      L' ∪ (L'.image (fun x => x + Pi.single u 1) ∪ L'.image (fun x => x + Pi.single v 1)) := by
    ext x
    simp only [LSet, L', Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_image, Sym2.mem_iff]
    constructor
    · rintro (h | ⟨w, (rfl | rfl), y, hy, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨y, hy, rfl⟩)
      · exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
    · rintro (h | (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩))
      · exact Or.inl h
      · exact Or.inr ⟨u, Or.inl rfl, y, hy, rfl⟩
      · exact Or.inr ⟨v, Or.inr rfl, y, hy, rfl⟩
  rw [hunion, ← Finset.union_sdiff_self_eq_union,
    Finset.card_union_of_disjoint disjoint_sdiff_self_right]
  congr 1
  -- Partition both sides by the coordinates outside `{u, v}`
  let W := {w : V // w ≠ u ∧ w ≠ v}
  let π₁ : (V → ℕ) → (W → ℕ) := fun x w => x w.1
  let π₂ : ({t : V // t ≠ v} → ℕ) → (W → ℕ) := fun z w => z ⟨w.1, w.2.2⟩
  let Bdr := (L'.image (fun x => x + Pi.single u 1) ∪ L'.image (fun x => x + Pi.single v 1)) \ L'
  let Con := LSet (conEdge u v huv es)
  let base := L'.image π₁
  have hBdr_sub : Bdr.image π₁ ⊆ base := by
    intro y hy
    simp only [Finset.mem_image, Bdr, Finset.mem_sdiff, Finset.mem_union] at hy
    obtain ⟨x, ⟨(⟨x₀, hx₀, rfl⟩ | ⟨x₀, hx₀, rfl⟩), _⟩, rfl⟩ := hy
    · refine Finset.mem_image.mpr ⟨x₀, hx₀, ?_⟩
      ext w; simp [π₁, Pi.single_apply, w.2.1]
    · refine Finset.mem_image.mpr ⟨x₀, hx₀, ?_⟩
      ext w; simp [π₁, Pi.single_apply, w.2.2]
  have hCon_sub : Con.image π₂ ⊆ base := by
    intro y hy
    simp only [Finset.mem_image, Con, conEdge] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hz' : z ∈ LSet (es.map (Sym2.map (conMap u v huv))) ∨
        z ∈ (LSet (es.map (Sym2.map (conMap u v huv)))).image
          (fun w => w + Pi.single ⟨u, huv⟩ 1) := by
      simp only [LSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_image, Sym2.mem_iff, or_self] at hz
      rcases hz with h | ⟨t, rfl, z₀, hz₀, rfl⟩
      · exact Or.inl h
      · exact Or.inr (Finset.mem_image.mpr ⟨z₀, hz₀, rfl⟩)
    rcases hz' with hz₀ | hz₀
    · obtain ⟨x₀, hx₀, hzx₀⟩ := (mem_LSet_conMap_iff u v huv es z).mp hz₀
      refine Finset.mem_image.mpr ⟨x₀, hx₀, ?_⟩
      ext w; simp [π₁, π₂, hzx₀ ⟨w.1, w.2.2⟩, w.2.1]
    · obtain ⟨z₀, hz₁, rfl⟩ := Finset.mem_image.mp hz₀
      obtain ⟨x₀, hx₀, hzx₀⟩ := (mem_LSet_conMap_iff u v huv es z₀).mp hz₁
      refine Finset.mem_image.mpr ⟨x₀, hx₀, ?_⟩
      ext w
      have hne : (⟨w.1, w.2.2⟩ : {t : V // t ≠ v}) ≠ ⟨u, huv⟩ :=
        fun h => w.2.1 (congrArg Subtype.val h)
      simp [π₁, π₂, Pi.single_apply, hne, hzx₀ ⟨w.1, w.2.2⟩, w.2.1]
  rw [Finset.card_eq_sum_card_fiberwise (f := π₁) (t := base) (fun x hx =>
      hBdr_sub (Finset.mem_image_of_mem π₁ hx)),
    Finset.card_eq_sum_card_fiberwise (f := π₂) (t := base) (fun z hz =>
      hCon_sub (Finset.mem_image_of_mem π₂ hz))]
  apply Finset.sum_congr rfl
  intro y hy
  obtain ⟨x_init, hx_init, hxy_init⟩ := Finset.mem_image.mp hy
  let S : Finset (ℕ × ℕ) := (L'.filter (fun x => π₁ x = y)).image (fun x => (x u, x v))
  have hS_ne : S.Nonempty := ⟨(x_init u, x_init v),
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx_init, hxy_init⟩)⟩
  let A := S.sup Prod.fst
  let B := S.sup Prod.snd
  let M := S.sup (fun p => p.1 + p.2)
  have hAM : A ≤ M := Finset.sup_le fun p hp =>
    le_trans (Nat.le_add_right p.1 p.2) (Finset.le_sup (f := fun q : ℕ × ℕ => q.1 + q.2) hp)
  have hBM : B ≤ M := Finset.sup_le fun p hp =>
    le_trans (Nat.le_add_left p.2 p.1) (Finset.le_sup (f := fun q : ℕ × ℕ => q.1 + q.2) hp)
  have hMAB : M ≤ A + B := Finset.sup_le fun p hp =>
    Nat.add_le_add (Finset.le_sup (f := Prod.fst) hp) (Finset.le_sup (f := Prod.snd) hp)
  -- Helper: reconstructing a point of `V → ℕ` from `(a, b)` and `y`
  let mkPt : ℕ × ℕ → (V → ℕ) := fun p w =>
    if hwu : w = u then p.1 else if hwv : w = v then p.2 else y ⟨w, hwu, hwv⟩
  have hmkPt_u : ∀ p, mkPt p u = p.1 := fun p => by simp [mkPt]
  have hmkPt_v : ∀ p, mkPt p v = p.2 := fun p => by simp [mkPt, huv.symm]
  have hmkPt_π : ∀ p, π₁ (mkPt p) = y := fun p => by
    ext w; simp [π₁, mkPt, w.2.1, w.2.2]
  have hmkPt_eq : ∀ x, π₁ x = y → mkPt (x u, x v) = x := by
    intro x hxy
    ext w
    by_cases hwu : w = u
    · subst hwu; simp [mkPt]
    · by_cases hwv : w = v
      · subst hwv; simp [mkPt, huv.symm]
      · simp only [mkPt, hwu, hwv, ↓reduceIte]
        exact (congrFun hxy ⟨w, hwu, hwv⟩).symm
  have hmemS_iff : ∀ p : ℕ × ℕ, p ∈ S ↔ mkPt p ∈ L' := by
    intro p
    simp only [S, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hx, hxy⟩, rfl⟩
      rwa [hmkPt_eq x hxy]
    · intro hp
      exact ⟨mkPt p, ⟨hp, hmkPt_π p⟩, Prod.ext (hmkPt_u p) (hmkPt_v p)⟩
  -- Downward closure of `S`
  have hS_down : ∀ a b a' b', (a, b) ∈ S → a' ≤ a → b' ≤ b → (a', b') ∈ S := by
    intro a b a' b' hab ha hb
    rw [hmemS_iff] at hab ⊢
    have h1 := LSet_downward_iter es hab (v := u) (k := a') (by rw [hmkPt_u]; exact ha)
    have h2 := LSet_downward_iter es h1 (v := v) (k := b') (by
      rw [Function.update_of_ne huv.symm, hmkPt_v]; exact hb)
    have heq : Function.update (Function.update (mkPt (a, b)) u a') v b' = mkPt (a', b') := by
      ext w
      by_cases hwv : w = v
      · subst hwv; simp [mkPt, huv.symm]
      · by_cases hwu : w = u
        · subst hwu; simp [mkPt, huv]
        · simp [Function.update_of_ne hwv, Function.update_of_ne hwu, mkPt, hwu, hwv]
    rwa [heq] at h2
  -- Trapezoid characterization of `S`
  have hS_trap : ∀ p : ℕ × ℕ, p ∈ S ↔ p.1 ≤ A ∧ p.2 ≤ B ∧ p.1 + p.2 ≤ M := by
    intro ⟨a, b⟩
    constructor
    · intro hp
      exact ⟨Finset.le_sup (f := Prod.fst) hp, Finset.le_sup (f := Prod.snd) hp,
        Finset.le_sup (f := fun q => q.1 + q.2) hp⟩
    · rintro ⟨ha, hb, hab⟩
      obtain ⟨⟨a₀, b₀⟩, hp₀, hM₀⟩ := S.exists_mem_eq_sup hS_ne (fun q => q.1 + q.2)
      -- Step `a₀` up to `a` or `b₀` up to `b`
      by_cases ha_le : a ≤ a₀
      · by_cases hb_le : b ≤ b₀
        · exact hS_down a₀ b₀ a b hp₀ ha_le hb_le
        · -- `b₀ < b`, step `b₀` up using `LSet_exchange` (swapping `u` and `v`)
          obtain ⟨⟨a₁, b₁⟩, hp₁, hB₁⟩ := S.exists_mem_eq_sup hS_ne Prod.snd
          have hstep : ∀ d a' b', (a', b') ∈ S → b' + d ≤ B →
              ∃ a'', (a'', b' + d) ∈ S ∧ a' ≤ a'' + d := by
            intro d
            induction d with
            | zero => intro a' b' h' _; exact ⟨a', by simpa using h', by omega⟩
            | succ d ih =>
              intro a' b' h' hle
              obtain ⟨x', hx', hrest', hxv', hxu'⟩ := LSet_exchange es huv.symm
                ((hmemS_iff _).mp h') ((hmemS_iff _).mp hp₁)
                (fun w hwv hwu => by simp [mkPt, hwu, hwv]) (by rw [hmkPt_v, hmkPt_v]; omega)
              have hπ' : π₁ x' = y := by
                ext w; simp only [π₁, hrest' w.1 w.2.2 w.2.1]; exact congrFun (hmkPt_π _) w
              have hmem' : (x' u, b' + 1) ∈ S := by
                rw [hmemS_iff]
                have heq : mkPt (x' u, b' + 1) = x' := by
                  have hxv : x' v = b' + 1 := by rw [hmkPt_v] at hxv'; exact hxv'
                  rw [← hxv]; exact hmkPt_eq x' hπ'
                rwa [heq]
              obtain ⟨a'', ha'', hle''⟩ := ih (x' u) (b' + 1) hmem' (by omega)
              refine ⟨a'', by convert ha'' using 2; omega, ?_⟩
              rw [hmkPt_u] at hxu'
              omega
          obtain ⟨a'', ha'', hle''⟩ := hstep (b - b₀) a₀ b₀ hp₀ (by omega)
          have hbe : b₀ + (b - b₀) = b := by omega
          rw [hbe] at ha''
          exact hS_down a'' b a b ha'' (by omega) le_rfl
      · -- `a₀ < a`, step `a₀` up using `LSet_exchange`
        obtain ⟨⟨a₁, b₁⟩, hp₁, hA₁⟩ := S.exists_mem_eq_sup hS_ne Prod.fst
        have hstep : ∀ d a' b', (a', b') ∈ S → a' + d ≤ A →
            ∃ b'', (a' + d, b'') ∈ S ∧ b' ≤ b'' + d := by
          intro d
          induction d with
          | zero => intro a' b' h' _; exact ⟨b', by simpa using h', by omega⟩
          | succ d ih =>
            intro a' b' h' hle
            obtain ⟨x', hx', hrest', hxu', hxv'⟩ := LSet_exchange es huv
              ((hmemS_iff _).mp h') ((hmemS_iff _).mp hp₁)
              (fun w hwu hwv => by simp [mkPt, hwu, hwv]) (by rw [hmkPt_u, hmkPt_u]; omega)
            have hπ' : π₁ x' = y := by
              ext w; simp only [π₁, hrest' w.1 w.2.1 w.2.2]; exact congrFun (hmkPt_π _) w
            have hmem' : (a' + 1, x' v) ∈ S := by
              rw [hmemS_iff]
              have heq : mkPt (a' + 1, x' v) = x' := by
                have hxu : x' u = a' + 1 := by rw [hmkPt_u] at hxu'; exact hxu'
                rw [← hxu]; exact hmkPt_eq x' hπ'
              rwa [heq]
            obtain ⟨b'', hb'', hle''⟩ := ih (a' + 1) (x' v) hmem' (by omega)
            refine ⟨b'', by convert hb'' using 2; omega, ?_⟩
            rw [hmkPt_v] at hxv'
            omega
        obtain ⟨b'', hb'', hle''⟩ := hstep (a - a₀) a₀ b₀ hp₀ (by omega)
        have hae : a₀ + (a - a₀) = a := by omega
        rw [hae] at hb''
        exact hS_down a b'' a b hb'' le_rfl (by omega)
  -- Card of Bdr fiber = card of trapezoid border = M + 2
  have hBdr_card : (Bdr.filter fun x => π₁ x = y).card = M + 2 := by
    rw [← card_trapezoid_border A B M hAM hBM hMAB S hS_trap]
    apply Finset.card_bij (fun x _ => (x u, x v))
    · intro x hx
      simp only [Finset.mem_filter, Bdr, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_image] at hx ⊢
      obtain ⟨⟨(⟨x₀, hx₀, rfl⟩ | ⟨x₀, hx₀, rfl⟩), hnot⟩, hxy⟩ := hx
      · refine ⟨Or.inl ⟨(x₀ u, x₀ v), (hmemS_iff _).mpr ?_, ?_⟩, fun hmem => hnot ?_⟩
        · have hπ₀ : π₁ x₀ = y := by
            ext w; have h := congrFun hxy w; simpa [π₁, Pi.single_apply, w.2.1] using h
          rwa [hmkPt_eq x₀ hπ₀]
        · simp [Pi.single_apply, huv.symm]
        · rw [hmemS_iff] at hmem
          rwa [hmkPt_eq _ hxy] at hmem
      · refine ⟨Or.inr ⟨(x₀ u, x₀ v), (hmemS_iff _).mpr ?_, ?_⟩, fun hmem => hnot ?_⟩
        · have hπ₀ : π₁ x₀ = y := by
            ext w; have h := congrFun hxy w; simpa [π₁, Pi.single_apply, w.2.2] using h
          rwa [hmkPt_eq x₀ hπ₀]
        · simp [Pi.single_apply, huv]
        · rw [hmemS_iff] at hmem
          rwa [hmkPt_eq _ hxy] at hmem
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [← hmkPt_eq x₁ (Finset.mem_filter.mp hx₁).2, ← hmkPt_eq x₂ (Finset.mem_filter.mp hx₂).2, heq]
    · intro p hp
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image] at hp
      refine ⟨mkPt p, ?_, Prod.ext (hmkPt_u p) (hmkPt_v p)⟩
      rw [Finset.mem_filter]
      refine ⟨?_, hmkPt_π p⟩
      rw [Finset.mem_sdiff]
      refine ⟨?_, fun hmem => hp.2 ((hmemS_iff p).mpr hmem)⟩
      rw [Finset.mem_union]
      rcases hp.1 with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · left
        refine Finset.mem_image.mpr ⟨mkPt q, (hmemS_iff q).mp hq, ?_⟩
        ext w
        by_cases hwu : w = u
        · subst hwu; simp [mkPt, Pi.single_apply]
        · by_cases hwv : w = v
          · subst hwv; simp [mkPt, Pi.single_apply, huv.symm]
          · simp [mkPt, Pi.single_apply, hwu, hwv]
      · right
        refine Finset.mem_image.mpr ⟨mkPt q, (hmemS_iff q).mp hq, ?_⟩
        ext w
        by_cases hwu : w = u
        · subst hwu; simp [mkPt, Pi.single_apply, huv]
        · by_cases hwv : w = v
          · subst hwv; simp [mkPt, Pi.single_apply, huv.symm]
          · simp [mkPt, Pi.single_apply, hwu, hwv]
  -- Card of Con fiber = M + 2 (values 0, 1, ..., M + 1 at `⟨u, huv⟩`)
  have hCon_card : (Con.filter fun z => π₂ z = y).card = M + 2 := by
    rw [← Finset.card_range (M + 2)]
    apply Finset.card_bij (fun z _ => z ⟨u, huv⟩)
    · intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨hzCon, hzy⟩ := hz
      rw [Finset.mem_range]
      have hz' : z ∈ LSet (es.map (Sym2.map (conMap u v huv))) ∨
          z ∈ (LSet (es.map (Sym2.map (conMap u v huv)))).image
            (fun w => w + Pi.single ⟨u, huv⟩ 1) := by
        simp only [Con, conEdge, LSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_image, Sym2.mem_iff, or_self] at hzCon
        rcases hzCon with h | ⟨t, rfl, z₀, hz₀, rfl⟩
        · exact Or.inl h
        · exact Or.inr (Finset.mem_image.mpr ⟨z₀, hz₀, rfl⟩)
      rcases hz' with hz₀ | hz₀
      · obtain ⟨x₀, hx₀, hzx₀⟩ := (mem_LSet_conMap_iff u v huv es z).mp hz₀
        have hπ₀ : π₁ x₀ = y := by
          ext w; have h := congrFun hzy w; simpa [π₁, π₂, hzx₀ ⟨w.1, w.2.2⟩, w.2.1] using h
        have hp₀ : (x₀ u, x₀ v) ∈ S := (hmemS_iff _).mpr (by rwa [hmkPt_eq x₀ hπ₀])
        have hle := (hS_trap _).mp hp₀
        have hzu : z ⟨u, huv⟩ = x₀ u + x₀ v := by simpa using hzx₀ ⟨u, huv⟩
        omega
      · obtain ⟨z₀, hz₁, rfl⟩ := Finset.mem_image.mp hz₀
        obtain ⟨x₀, hx₀, hzx₀⟩ := (mem_LSet_conMap_iff u v huv es z₀).mp hz₁
        have hπ₀ : π₁ x₀ = y := by
          ext w
          have h := congrFun hzy w
          have hne : (⟨w.1, w.2.2⟩ : {t : V // t ≠ v}) ≠ ⟨u, huv⟩ :=
            fun heq => w.2.1 (congrArg Subtype.val heq)
          simpa [π₁, π₂, Pi.single_apply, hne, hzx₀ ⟨w.1, w.2.2⟩, w.2.1] using h
        have hp₀ : (x₀ u, x₀ v) ∈ S := (hmemS_iff _).mpr (by rwa [hmkPt_eq x₀ hπ₀])
        have hle := (hS_trap _).mp hp₀
        have hzu : (z₀ + (Pi.single ⟨u, huv⟩ 1 : {t : V // t ≠ v} → ℕ)) ⟨u, huv⟩ = x₀ u + x₀ v + 1 := by
          simp [Pi.single_eq_same, hzx₀ ⟨u, huv⟩]
        omega
    · intro z₁ hz₁ z₂ hz₂ heq
      ext ⟨w, hwv⟩
      by_cases hwu : w = u
      · have hw_eq : (⟨w, hwv⟩ : {t : V // t ≠ v}) = ⟨u, huv⟩ := Subtype.ext hwu
        rw [hw_eq]; exact heq
      · have h1 := congrFun (Finset.mem_filter.mp hz₁).2 ⟨w, hwu, hwv⟩
        have h2 := congrFun (Finset.mem_filter.mp hz₂).2 ⟨w, hwu, hwv⟩
        exact h1.trans h2.symm
    · intro k hk
      rw [Finset.mem_range] at hk
      let z_k : {t : V // t ≠ v} → ℕ := fun w =>
        if h : w.1 = u then k else y ⟨w.1, h, w.2⟩
      refine ⟨z_k, Finset.mem_filter.mpr ⟨?_, by ext w; simp [π₂, z_k, w.2.1]⟩, by simp [z_k]⟩
      by_cases hkM : k ≤ M
      · -- Find `(a, b) ∈ S` with `a + b = k`
        obtain ⟨⟨a₀, b₀⟩, hp₀, hM₀⟩ := S.exists_mem_eq_sup hS_ne (fun q => q.1 + q.2)
        have hex : ∃ a b, (a, b) ∈ S ∧ a + b = k := by
          by_cases hka : k ≤ a₀
          · exact ⟨k, 0, hS_down a₀ b₀ k 0 hp₀ hka (Nat.zero_le _), by omega⟩
          · exact ⟨a₀, k - a₀, hS_down a₀ b₀ a₀ (k - a₀) hp₀ le_rfl (by omega), by omega⟩
        obtain ⟨a, b, hab, hsum⟩ := hex
        apply Finset.mem_union_left
        rw [mem_LSet_conMap_iff]
        refine ⟨mkPt (a, b), (hmemS_iff _).mp hab, fun w => ?_⟩
        by_cases hwu : w.1 = u
        · simp [z_k, hwu, hmkPt_u, hmkPt_v, hsum]
        · simp [z_k, hwu, mkPt, w.2]
      · have hk_eq : k = M + 1 := by omega
        subst hk_eq
        obtain ⟨⟨a₀, b₀⟩, hp₀, hM₀⟩ := S.exists_mem_eq_sup hS_ne (fun q => q.1 + q.2)
        dsimp only [Con, conEdge, LSet]
        apply Finset.mem_union_right
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, Sym2.mem_iff, or_self]
        refine ⟨⟨u, huv⟩, rfl, fun w => if h : w.1 = u then M else y ⟨w.1, h, w.2⟩, ?_, ?_⟩
        · rw [mem_LSet_conMap_iff]
          refine ⟨mkPt (a₀, b₀), (hmemS_iff _).mp hp₀, fun w => ?_⟩
          by_cases hwu : w.1 = u
          · simp only [hwu, ↓reduceDIte, ↓reduceIte, hmkPt_u, hmkPt_v]
            exact hM₀
          · simp [hwu, mkPt, w.2]
        · ext w
          by_cases hwu : w.1 = u
          · have hweq : w = ⟨u, huv⟩ := Subtype.ext hwu
            rw [hweq]; simp [z_k, Pi.single_eq_same]
          · have hwne : w ≠ ⟨u, huv⟩ := fun h => hwu (congrArg Subtype.val h)
            simp [Pi.single_eq_of_ne hwne, z_k, hwu]
  rw [hBdr_card, hCon_card]

/-- Equivalence between `isSome` indices of `l` and indices of `l.filterMap f`. -/
def filterMapEquiv {α β : Type*} (f : α → Option β) :
    ∀ (l : List α),
      {e : {j : Fin l.length // (f (l.get j)).isSome} ≃ Fin (l.filterMap f).length //
        ∀ j, f (l.get j.1) = some ((l.filterMap f).get (e j))}
  | [] => ⟨⟨fun j => j.1.elim0, fun j => j.elim0, fun j => j.1.elim0, fun j => j.elim0⟩,
      fun j => j.1.elim0⟩
  | a :: as =>
    match hfa : f a with
    | none =>
      let ⟨e, he⟩ := filterMapEquiv f as
      have hlen : (List.filterMap f (a :: as)).length = (as.filterMap f).length := by
        simp [List.filterMap_cons, hfa]
      have hne0 : ∀ (j : Fin (a :: as).length), (f ((a :: as).get j)).isSome → j ≠ 0 := by
        intro j hj h0; subst h0; simp [hfa] at hj
      have hget_pred : ∀ (j : Fin (a :: as).length) (h0 : j ≠ 0),
          (a :: as).get j = as.get (j.pred h0) := by
        intro j h0
        cases j using Fin.cases with
        | zero => exact absurd rfl h0
        | succ j' => simp
      ⟨{ toFun := fun ⟨j, hj⟩ =>
          Fin.cast hlen.symm (e ⟨j.pred (hne0 j hj), by
            rw [← hget_pred j (hne0 j hj)]; exact hj⟩)
         invFun := fun k =>
          ⟨(e.symm (Fin.cast hlen k)).1.succ, by
            simpa using (e.symm (Fin.cast hlen k)).2⟩
         left_inv := fun ⟨j, hj⟩ => by
          apply Subtype.ext
          have hcast : Fin.cast hlen (Fin.cast hlen.symm
              (e ⟨j.pred (hne0 j hj), by rw [← hget_pred j (hne0 j hj)]; exact hj⟩)) =
              e ⟨j.pred (hne0 j hj), by rw [← hget_pred j (hne0 j hj)]; exact hj⟩ := by
            ext; rfl
          simp only [hcast, Equiv.symm_apply_apply, Fin.succ_pred]
         right_inv := fun k => by
          apply Fin.ext
          simp only [Fin.val_cast]
          have hsub : ∀ (h0 : (e.symm (Fin.cast hlen k)).1.succ ≠ 0)
              (hprop : (f (as.get ((e.symm (Fin.cast hlen k)).1.succ.pred h0))).isSome = true),
              (⟨(e.symm (Fin.cast hlen k)).1.succ.pred h0, hprop⟩ :
                {j : Fin as.length // (f (as.get j)).isSome}) = e.symm (Fin.cast hlen k) :=
            fun h0 _ => Subtype.ext (Fin.ext (by simp))
          rw [hsub, Equiv.apply_symm_apply]
          rfl },
       fun ⟨j, hj⟩ => by
        dsimp only [Equiv.coe_fn_mk]
        have h1 := he ⟨j.pred (hne0 j hj), by rw [← hget_pred j (hne0 j hj)]; exact hj⟩
        have hget2 : (List.filterMap f (a :: as)).get
            (Fin.cast hlen.symm (e ⟨j.pred (hne0 j hj), by rw [← hget_pred j (hne0 j hj)]; exact hj⟩)) =
            (as.filterMap f).get (e ⟨j.pred (hne0 j hj), by rw [← hget_pred j (hne0 j hj)]; exact hj⟩) := by
          simp only [List.filterMap_cons, hfa, List.get_eq_getElem]
          rfl
        rw [hget2, ← h1]
        exact congrArg f (hget_pred j (hne0 j hj))⟩
    | some b =>
      let ⟨e, he⟩ := filterMapEquiv f as
      have hlen : (List.filterMap f (a :: as)).length = (as.filterMap f).length + 1 := by
        simp [List.filterMap_cons, hfa]
      ⟨{ toFun := fun ⟨j, hj⟩ =>
          Fin.cast hlen.symm (match j, hj with
            | ⟨0, _⟩, _ => 0
            | ⟨j' + 1, hlt⟩, hj => (e ⟨⟨j', Nat.lt_of_succ_lt_succ hlt⟩, by simpa using hj⟩).succ)
         invFun := fun k =>
          match Fin.cast hlen k with
          | ⟨0, _⟩ => ⟨⟨0, Nat.zero_lt_succ _⟩, by simp [hfa]⟩
          | ⟨k' + 1, hlt⟩ =>
            let y := e.symm ⟨k', Nat.lt_of_succ_lt_succ hlt⟩
            ⟨y.1.succ, by simpa using y.2⟩
         left_inv := fun ⟨j, hj⟩ => by
          apply Subtype.ext
          have hcast : ∀ x : Fin ((as.filterMap f).length + 1),
              Fin.cast hlen (Fin.cast hlen.symm x) = x := fun x => Fin.ext rfl
          simp only [hcast]
          rcases j with ⟨_ | j', hlt⟩
          · rfl
          · apply Fin.ext
            dsimp only
            have hEq : e.symm (e ⟨⟨j', Nat.lt_of_succ_lt_succ hlt⟩, by simpa using hj⟩) =
                ⟨⟨j', Nat.lt_of_succ_lt_succ hlt⟩, by simpa using hj⟩ := Equiv.symm_apply_apply e _
            exact congrArg (fun z : {j : Fin as.length // (f (as.get j)).isSome} => z.1.1 + 1) hEq
         right_inv := fun k => by
          apply Fin.ext
          simp only [Fin.val_cast]
          cases hk : Fin.cast hlen k with
          | mk kv hlt =>
            cases kv with
            | zero =>
              have hk0 : k.1 = 0 := by have := congrArg Fin.val hk; simpa using this
              simp [hk0]
            | succ k' =>
              have hks : k.1 = k' + 1 := by have := congrArg Fin.val hk; simpa using this
              dsimp only [Fin.succ]
              have hEq : e (e.symm ⟨k', Nat.lt_of_succ_lt_succ hlt⟩) = ⟨k', Nat.lt_of_succ_lt_succ hlt⟩ :=
                Equiv.apply_symm_apply e _
              have hval : (e (e.symm ⟨k', Nat.lt_of_succ_lt_succ hlt⟩)).1 = k' := congrArg Fin.val hEq
              simpa [hks] using congrArg Nat.succ hval },
       fun ⟨j, hj⟩ => by
        dsimp only [Equiv.coe_fn_mk]
        rcases j with ⟨_ | j', hlt⟩
        · simp only [List.get_eq_getElem, List.getElem_cons_zero, hfa, List.filterMap_cons]
          rfl
        · have h1 := he ⟨⟨j', Nat.lt_of_succ_lt_succ hlt⟩, by simpa using hj⟩
          simp only [List.get_eq_getElem, List.getElem_cons_succ, Fin.val_cast, Fin.val_succ,
            List.filterMap_cons, hfa] at h1 ⊢
          exact h1⟩

lemma card_CSet_loop {V : Type*} [Fintype V] [DecidableEq V] (v : V) (es : List (Sym2 V)) :
    (CSet (s(v, v) :: es)).card = (CSet es).card + (CSet (delVert v es)).card := by
  classical
  let e0 : V ⊕ Fin (s(v, v) :: es).length := Sum.inr 0
  have hsplit : CSet (s(v, v) :: es) =
      (CSet (s(v, v) :: es)).filter (fun H => e0 ∉ H) ∪
      (CSet (s(v, v) :: es)).filter (fun H => e0 ∈ H) := by
    ext H; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [hsplit, Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
  congr 1
  · -- `e0 ∉ H` bijects with `CSet es`
    let emb : V ⊕ Fin es.length ↪ V ⊕ Fin (s(v, v) :: es).length :=
      ⟨fun x => match x with | Sum.inl w => Sum.inl w | Sum.inr j => Sum.inr j.succ, by
        intro x₁ x₂ h
        cases x₁ <;> cases x₂ <;> simp at h
        · exact congrArg Sum.inl h
        · exact congrArg Sum.inr h⟩
    symm
    apply Finset.card_bij (fun H _ => H.map emb)
    · intro H hH
      simp only [CSet, Finset.mem_filter, Finset.mem_univ, true_and, IsChoosable] at hH ⊢
      obtain ⟨hcard, c, hce, hinj⟩ := hH
      refine ⟨⟨by rw [Finset.card_map, hcard],
        fun x => match x with
          | Sum.inl w => c (Sum.inl w)
          | Sum.inr j => Fin.cases v (fun j' => c (Sum.inr j')) j,
        fun x hx => ?_, fun x₁ hx₁ x₂ hx₂ heq => ?_⟩, ?_⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
        cases y with
        | inl w => exact hce (Sum.inl w) hy
        | inr j => exact hce (Sum.inr j) hy
      · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_map.mp hx₁
        obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_map.mp hx₂
        have hy : c y₁ = c y₂ := by cases y₁ <;> cases y₂ <;> exact heq
        exact congrArg emb (hinj hy₁ hy₂ hy)
      · intro hmem
        obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hmem
        cases y with
        | inl w => simp [emb, e0] at hy
        | inr j => simp [emb, e0] at hy
    · intro H₁ _ H₂ _ h; exact Finset.map_injective emb h
    · intro H hH
      simp only [Finset.mem_filter, CSet, Finset.mem_univ, true_and, IsChoosable] at hH
      obtain ⟨⟨hcard, c, hce, hinj⟩, hnot0⟩ := hH
      let H' : Finset (V ⊕ Fin es.length) := Finset.univ.filter (fun y => emb y ∈ H)
      have hmap : H'.map emb = H := by
        ext x
        simp only [Finset.mem_map, H', Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hx
          cases x with
          | inl w => exact ⟨Sum.inl w, hx, rfl⟩
          | inr j =>
            cases j using Fin.cases with
            | zero => exact absurd hx hnot0
            | succ j' => exact ⟨Sum.inr j', hx, rfl⟩
      refine ⟨H', ?_, hmap⟩
      simp only [CSet, Finset.mem_filter, Finset.mem_univ, true_and, IsChoosable]
      refine ⟨by rw [← Finset.card_map emb, hmap, hcard], c ∘ emb, fun y hy => ?_, ?_⟩
      · have hym : emb y ∈ H := (Finset.mem_filter.mp hy).2
        have h := hce (emb y) hym
        cases y with
        | inl w => exact h
        | inr j => exact h
      · intro y₁ hy₁ y₂ hy₂ heq
        exact emb.injective (hinj (Finset.mem_filter.mp hy₁).2 (Finset.mem_filter.mp hy₂).2 heq)
  · -- `e0 ∈ H` bijects with `CSet (delVert v es)`
    obtain ⟨fEq, hfEq⟩ := filterMapEquiv (delVertEdge v) es
    let emb : {w : V // w ≠ v} ⊕ Fin (delVert v es).length ↪ V ⊕ Fin (s(v, v) :: es).length :=
      ⟨fun x => match x with
        | Sum.inl w => Sum.inl w.1
        | Sum.inr k => Sum.inr (fEq.symm k).1.succ, by
        intro x₁ x₂ h
        cases x₁ <;> cases x₂ <;> simp at h
        · exact congrArg Sum.inl (Subtype.ext h)
        · exact congrArg Sum.inr (fEq.symm.injective (Subtype.ext h))⟩
    have he0_not_range : ∀ y, emb y ≠ e0 := by
      intro y h
      cases y with
      | inl w => simp [emb, e0] at h
      | inr k => simp [emb, e0] at h
    symm
    apply Finset.card_bij (fun H' _ => insert e0 (H'.map emb))
    · intro H' hH'
      simp only [CSet, Finset.mem_filter, Finset.mem_univ, true_and, IsChoosable] at hH' ⊢
      obtain ⟨hcard, c', hc'e, hc'inj⟩ := hH'
      have hnot0 : e0 ∉ H'.map emb := by
        intro hm; obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hm; exact he0_not_range y hy
      have hcardV : Fintype.card {w : V // w ≠ v} + 1 = Fintype.card V := card_subtype_ne v
      let c : V ⊕ Fin (s(v, v) :: es).length → V := fun x =>
        if h : x = e0 then v
        else match x with
          | Sum.inl w => if hw : w = v then v else (c' (Sum.inl ⟨w, hw⟩)).1
          | Sum.inr j =>
            Fin.cases v (fun j' =>
              if hj : (delVertEdge v (es.get j')).isSome then
                (c' (Sum.inr (fEq ⟨j', hj⟩))).1
              else v) j
      have hc_emb : ∀ y, c (emb y) = (c' y).1 := by
        intro y
        cases y with
        | inl w =>
          have hne : (Sum.inl w.1 : V ⊕ Fin (s(v, v) :: es).length) ≠ e0 := he0_not_range (Sum.inl w)
          change (if h : (Sum.inl w.1 : V ⊕ Fin (s(v, v) :: es).length) = e0 then v else _) = (c' (Sum.inl w)).1
          rw [dif_neg hne]
          change (if hw : w.1 = v then v else (c' (Sum.inl ⟨w.1, hw⟩)).1) = (c' (Sum.inl w)).1
          rw [dif_neg w.2]
        | inr k =>
          have hne : (Sum.inr (fEq.symm k).1.succ : V ⊕ Fin (s(v, v) :: es).length) ≠ e0 :=
            he0_not_range (Sum.inr k)
          change (if h : (Sum.inr (fEq.symm k).1.succ : V ⊕ Fin (s(v, v) :: es).length) = e0 then v else _) =
            (c' (Sum.inr k)).1
          rw [dif_neg hne]
          change (if hj : (delVertEdge v (es.get (fEq.symm k).1)).isSome then
            (c' (Sum.inr (fEq ⟨(fEq.symm k).1, hj⟩))).1 else v) = (c' (Sum.inr k)).1
          rw [dif_pos (fEq.symm k).2]
          have hEq : fEq (fEq.symm k) = k := Equiv.apply_symm_apply fEq k
          rw [hEq]
      refine ⟨⟨by rw [Finset.card_insert_of_notMem hnot0, Finset.card_map, hcard]; omega,
        c, fun x hx => ?_, fun x₁ hx₁ x₂ hx₂ heq => ?_⟩, Finset.mem_insert_self _ _⟩
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · dsimp only [c]; rw [dif_pos rfl]; exact Sym2.mem_mk_left v v
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
          rw [hc_emb y]
          have h := hc'e y hy
          cases y with
          | inl w =>
            simp only [edgeOf, Sym2.mem_iff, or_self] at h
            change (c' (Sum.inl w)).1 ∈ s(w.1, w.1)
            simpa using congrArg Subtype.val h
          | inr k =>
            have hk := hfEq (fEq.symm k)
            have hEq : fEq (fEq.symm k) = k := Equiv.apply_symm_apply fEq k
            rw [hEq] at hk
            exact (mem_delVertEdge_iff v _ _ hk (c' (Sum.inr k))).mp h
      · rcases Finset.mem_insert.mp hx₁ with rfl | hx₁ <;>
        rcases Finset.mem_insert.mp hx₂ with rfl | hx₂
        · rfl
        · obtain ⟨y₂, _, rfl⟩ := Finset.mem_map.mp hx₂
          rw [hc_emb y₂] at heq
          simp only [c, ↓reduceDIte] at heq
          exact absurd heq.symm (c' y₂).2
        · obtain ⟨y₁, _, rfl⟩ := Finset.mem_map.mp hx₁
          rw [hc_emb y₁] at heq
          simp only [c, ↓reduceDIte] at heq
          exact absurd heq (c' y₁).2
        · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_map.mp hx₁
          obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_map.mp hx₂
          rw [hc_emb y₁, hc_emb y₂] at heq
          exact congrArg emb (hc'inj hy₁ hy₂ (Subtype.ext heq))
    · intro H₁ _ H₂ _ heq
      have hnot₁ : e0 ∉ H₁.map emb := fun hm => by
        obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hm; exact he0_not_range y hy
      have hnot₂ : e0 ∉ H₂.map emb := fun hm => by
        obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hm; exact he0_not_range y hy
      have hmap : H₁.map emb = H₂.map emb := by
        have := congrArg (fun S => S.erase e0) heq
        simpa [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] using this
      exact Finset.map_injective emb hmap
    · intro H hH
      simp only [Finset.mem_filter, CSet, Finset.mem_univ, true_and, IsChoosable] at hH
      obtain ⟨⟨hcard, c, hce, hinj⟩, hmem0⟩ := hH
      have hc0 : c e0 = v := by
        have h := hce e0 hmem0
        simpa [e0, edgeOf] using h
      have hc_ne_v : ∀ x ∈ H, x ≠ e0 → c x ≠ v := by
        intro x hx hne heq
        exact hne (hinj hx hmem0 (heq.trans hc0.symm))
      let H' : Finset ({w : V // w ≠ v} ⊕ Fin (delVert v es).length) :=
        Finset.univ.filter (fun y => emb y ∈ H)
      have hmap : insert e0 (H'.map emb) = H := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_map, H', Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨y, hy, rfl⟩)
          · exact hmem0
          · exact hy
        · intro hx
          by_cases hx0 : x = e0
          · exact Or.inl hx0
          · right
            cases x with
            | inl w =>
              have hwv : w ≠ v := by
                intro hw
                have h := hce (Sum.inl w) hx
                simp only [edgeOf, Sym2.mem_iff, or_self] at h
                exact hc_ne_v (Sum.inl w) hx hx0 (h.trans hw)
              exact ⟨Sum.inl ⟨w, hwv⟩, hx, rfl⟩
            | inr j =>
              cases j using Fin.cases with
              | zero => exact absurd rfl hx0
              | succ j' =>
                have hisSome : (delVertEdge v (es.get j')).isSome := by
                  cases hd : delVertEdge v (es.get j') with
                  | none =>
                    have hev := (delVertEdge_eq_none_iff v _).mp hd
                    have h := hce (Sum.inr j'.succ) hx
                    simp only [edgeOf, List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ] at h
                    rw [show es[j'.1] = es.get j' from rfl, hev] at h
                    simp only [Sym2.mem_iff, or_self] at h
                    exact absurd h (hc_ne_v _ hx hx0)
                  | some _ => rfl
                refine ⟨Sum.inr (fEq ⟨j', hisSome⟩), ?_, ?_⟩
                · simpa [emb] using hx
                · simp [emb]
      have hnot0 : e0 ∉ H'.map emb := fun hm => by
        obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hm; exact he0_not_range y hy
      have hcardV : Fintype.card {w : V // w ≠ v} + 1 = Fintype.card V := card_subtype_ne v
      refine ⟨H', ?_, hmap⟩
      simp only [CSet, Finset.mem_filter, Finset.mem_univ, true_and, IsChoosable]
      have hH'card : H'.card = Fintype.card {w : V // w ≠ v} := by
        have h1 : (insert e0 (H'.map emb)).card = Fintype.card V := by rw [hmap, hcard]
        rw [Finset.card_insert_of_notMem hnot0, Finset.card_map] at h1
        omega
      have hc_emb_ne : ∀ y ∈ H', c (emb y) ≠ v := fun y hy =>
        hc_ne_v (emb y) (Finset.mem_filter.mp hy).2 (he0_not_range y)
      refine ⟨hH'card, fun y =>
        if h : y ∈ H' then ⟨c (emb y), hc_emb_ne y h⟩
        else match y with
          | Sum.inl w => w
          | Sum.inr k => ((delVert v es).get k).out.1,
        fun y hy => ?_, fun y₁ hy₁ y₂ hy₂ heq => ?_⟩
      · simp only [hy, ↓reduceDIte]
        have h := hce (emb y) (Finset.mem_filter.mp hy).2
        cases y with
        | inl w =>
          change c (Sum.inl w.1) ∈ s(w.1, w.1) at h
          simp only [Sym2.mem_iff, or_self] at h
          change (⟨c (emb (Sum.inl w)), hc_emb_ne _ hy⟩ : {t : V // t ≠ v}) ∈ s(w, w)
          simp only [Sym2.mem_iff, or_self]
          exact Subtype.ext h
        | inr k =>
          have hk := hfEq (fEq.symm k)
          have hEq : fEq (fEq.symm k) = k := Equiv.apply_symm_apply fEq k
          rw [hEq] at hk
          exact (mem_delVertEdge_iff v _ _ hk _).mpr h
      · dsimp only at heq
        rw [dif_pos (Finset.mem_coe.mp hy₁), dif_pos (Finset.mem_coe.mp hy₂)] at heq
        exact emb.injective (hinj (Finset.mem_filter.mp hy₁).2 (Finset.mem_filter.mp hy₂).2
          (congrArg Subtype.val heq))

lemma card_CSet_edge {V : Type*} [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v)
    (es : List (Sym2 V)) :
    (CSet (s(u, v) :: es)).card = (CSet es).card + (CSet (conEdge u v huv es)).card := by
  classical
  let e0 : V ⊕ Fin (s(u, v) :: es).length := Sum.inr 0
  have hsplit : CSet (s(u, v) :: es) =
      (CSet (s(u, v) :: es)).filter (fun H => e0 ∉ H) ∪
      (CSet (s(u, v) :: es)).filter (fun H => e0 ∈ H) := by
    ext H; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [hsplit, Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
  congr 1
  · -- `e0 ∉ H` bijects with `CSet es`
    let emb : V ⊕ Fin es.length ↪ V ⊕ Fin (s(u, v) :: es).length :=
      ⟨fun x => match x with | Sum.inl w => Sum.inl w | Sum.inr j => Sum.inr j.succ, by
        intro x₁ x₂ h
        cases x₁ <;> cases x₂ <;> simp at h
        · exact congrArg Sum.inl h
        · exact congrArg Sum.inr h⟩
    symm
    apply Finset.card_bij (fun H _ => H.map emb)
    · intro H hH
      simp only [CSet, Finset.mem_filter, Finset.mem_univ, true_and, IsChoosable] at hH ⊢
      obtain ⟨hcard, c, hce, hinj⟩ := hH
      refine ⟨⟨by rw [Finset.card_map, hcard],
        fun x => match x with
          | Sum.inl w => c (Sum.inl w)
          | Sum.inr j => Fin.cases u (fun j' => c (Sum.inr j')) j,
        fun x hx => ?_, fun x₁ hx₁ x₂ hx₂ heq => ?_⟩, ?_⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
        cases y with
        | inl w => exact hce (Sum.inl w) hy
        | inr j => exact hce (Sum.inr j) hy
      · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_map.mp hx₁
        obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_map.mp hx₂
        have hy : c y₁ = c y₂ := by cases y₁ <;> cases y₂ <;> exact heq
        exact congrArg emb (hinj hy₁ hy₂ hy)
      · intro hmem
        obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hmem
        cases y with
        | inl w => simp [emb, e0] at hy
        | inr j => simp [emb, e0] at hy
    · intro H₁ _ H₂ _ h; exact Finset.map_injective emb h
    · intro H hH
      simp only [Finset.mem_filter, CSet, Finset.mem_univ, true_and, IsChoosable] at hH
      obtain ⟨⟨hcard, c, hce, hinj⟩, hnot0⟩ := hH
      let H' : Finset (V ⊕ Fin es.length) := Finset.univ.filter (fun y => emb y ∈ H)
      have hmap : H'.map emb = H := by
        ext x
        simp only [Finset.mem_map, H', Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hx
          cases x with
          | inl w => exact ⟨Sum.inl w, hx, rfl⟩
          | inr j =>
            cases j using Fin.cases with
            | zero => exact absurd hx hnot0
            | succ j' => exact ⟨Sum.inr j', hx, rfl⟩
      refine ⟨H', ?_, hmap⟩
      simp only [CSet, Finset.mem_filter, Finset.mem_univ, true_and, IsChoosable]
      refine ⟨by rw [← Finset.card_map emb, hmap, hcard], c ∘ emb, fun y hy => ?_, ?_⟩
      · have hym : emb y ∈ H := (Finset.mem_filter.mp hy).2
        have h := hce (emb y) hym
        cases y with
        | inl w => exact h
        | inr j => exact h
      · intro y₁ hy₁ y₂ hy₂ heq
        exact emb.injective (hinj (Finset.mem_filter.mp hy₁).2 (Finset.mem_filter.mp hy₂).2 heq)
  · -- `e0 ∈ H` bijects with `CSet (conEdge u v huv es)`
    have hlen_con : (conEdge u v huv es).length = es.length + 1 := by simp [conEdge]
    let emb : {t : V // t ≠ v} ⊕ Fin (conEdge u v huv es).length ↪
        V ⊕ Fin (s(u, v) :: es).length :=
      ⟨fun x => match x with
        | Sum.inl w => Sum.inl w.1
        | Sum.inr k =>
          Fin.cases (Sum.inl v) (fun j => Sum.inr j.succ) (Fin.cast hlen_con k), by
        intro x₁ x₂ h
        cases x₁ with
        | inl w₁ =>
          cases x₂ with
          | inl w₂ => exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
          | inr k₂ =>
            cases hk₂ : Fin.cast hlen_con k₂ using Fin.cases with
            | zero =>
              simp only [hk₂, Fin.cases_zero, Sum.inl.injEq] at h
              exact absurd h w₁.2
            | succ j₂ =>
              simp only [hk₂, Fin.cases_succ] at h
              simp at h
        | inr k₁ =>
          cases x₂ with
          | inl w₂ =>
            cases hk₁ : Fin.cast hlen_con k₁ using Fin.cases with
            | zero =>
              simp only [hk₁, Fin.cases_zero, Sum.inl.injEq] at h
              exact absurd h.symm w₂.2
            | succ j₁ =>
              simp only [hk₁, Fin.cases_succ] at h
              simp at h
          | inr k₂ =>
            apply congrArg Sum.inr
            apply Fin.ext
            have hcast_eq : Fin.cast hlen_con k₁ = Fin.cast hlen_con k₂ := by
              cases hk₁ : Fin.cast hlen_con k₁ using Fin.cases with
              | zero =>
                cases hk₂ : Fin.cast hlen_con k₂ using Fin.cases with
                | zero => rfl
                | succ j₂ => simp only [hk₁, hk₂, Fin.cases_zero, Fin.cases_succ] at h; simp at h
              | succ j₁ =>
                cases hk₂ : Fin.cast hlen_con k₂ using Fin.cases with
                | zero => simp only [hk₁, hk₂, Fin.cases_zero, Fin.cases_succ] at h; simp at h
                | succ j₂ =>
                  simp only [hk₁, hk₂, Fin.cases_succ, Sum.inr.injEq] at h
                  exact congrArg Fin.succ (Fin.succ_injective _ h)
            simpa using congrArg Fin.val hcast_eq⟩
    have he0_not_range : ∀ y, emb y ≠ e0 := by
      intro y h
      cases y with
      | inl w => simp [emb, e0] at h
      | inr k =>
        cases hk : Fin.cast hlen_con k using Fin.cases with
        | zero => simp [emb, hk, e0] at h
        | succ j => simp [emb, hk, e0] at h
    have hedge_con : ∀ y, edgeOf (conEdge u v huv es) y =
        Sym2.map (conMap u v huv) (edgeOf (s(u, v) :: es) (emb y)) := by
      intro y
      cases y with
      | inl w =>
        simp [edgeOf, emb, conMap, w.2]
      | inr k =>
        change (conEdge u v huv es).get k =
          Sym2.map (conMap u v huv) (edgeOf (s(u, v) :: es)
            (Fin.cases (Sum.inl v) (fun j => Sum.inr j.succ) (Fin.cast hlen_con k)))
        cases hk : Fin.cast hlen_con k using Fin.cases with
        | zero =>
          have hk0 : k.1 = 0 := by have := congrArg Fin.val hk; simpa using this
          rw [Fin.cases_zero, List.get_eq_getElem]
          simp [hk0, conEdge, edgeOf, conMap]
        | succ j =>
          have hkj : k.1 = j.1 + 1 := by have := congrArg Fin.val hk; simpa using this
          rw [Fin.cases_succ, List.get_eq_getElem]
          simp [hkj, conEdge, edgeOf]
    have hcardV : Fintype.card {t : V // t ≠ v} + 1 = Fintype.card V := card_subtype_ne v
    symm
    apply Finset.card_bij (fun H' _ => insert e0 (H'.map emb))
    · intro H' hH'
      simp only [CSet, Finset.mem_filter, Finset.mem_univ, true_and, IsChoosable] at hH' ⊢
      obtain ⟨hcard, c', hc'e, hc'inj⟩ := hH'
      have hnot0 : e0 ∉ H'.map emb := fun hm => by
        obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hm; exact he0_not_range y hy
      -- `c'` maps `H'` bijectively onto `{t : V // t ≠ v}`, so find the unique `y* ∈ H'` with `c' y* = ⟨u, huv⟩`
      have hsurj : (H'.image c') = Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [Finset.card_image_of_injOn hc'inj, hcard, Finset.card_univ]
      have hu_img : (⟨u, huv⟩ : {t : V // t ≠ v}) ∈ H'.image c' := by
        rw [hsurj]; exact Finset.mem_univ _
      obtain ⟨yStar, hyStar, hcyStar⟩ := Finset.mem_image.mp hu_img
      -- Since `⟨u, huv⟩ ∈ Sym2.map (conMap u v huv) (edgeOf ... (emb yStar))`, either `u` or `v` is in `edgeOf ... (emb yStar)`
      have huv_mem : u ∈ edgeOf (s(u, v) :: es) (emb yStar) ∨ v ∈ edgeOf (s(u, v) :: es) (emb yStar) := by
        have h := hc'e yStar hyStar
        rw [hcyStar, hedge_con yStar, Sym2.mem_map] at h
        obtain ⟨a, ha, hat⟩ := h
        by_cases hav : a = v
        · exact Or.inr (hav ▸ ha)
        · have hau : a = u := by
            have := congrArg Subtype.val hat
            simpa [conMap, hav] using this
          exact Or.inl (hau ▸ ha)
      let liftU : V := if u ∈ edgeOf (s(u, v) :: es) (emb yStar) then u else v
      let liftE0 : V := if u ∈ edgeOf (s(u, v) :: es) (emb yStar) then v else u
      have hlift_ne : liftU ≠ liftE0 := by
        simp only [liftU, liftE0]; split_ifs <;> [exact huv; exact huv.symm]
      have hliftU_mem : liftU ∈ edgeOf (s(u, v) :: es) (emb yStar) := by
        simp only [liftU]; split_ifs with hu
        · exact hu
        · exact huv_mem.resolve_left hu
      have hliftE0_mem : liftE0 ∈ edgeOf (s(u, v) :: es) e0 := by
        dsimp only [liftE0]
        split_ifs
        · exact Sym2.mem_mk_right u v
        · exact Sym2.mem_mk_left u v
      let c : V ⊕ Fin (s(u, v) :: es).length → V := fun x =>
        if x = e0 then liftE0
        else if x = emb yStar then liftU
        else if h : ∃ y, emb y = x then (c' (Classical.choose h)).1
        else u
      have hc_emb : ∀ y, y ≠ yStar → c (emb y) = (c' y).1 := by
        intro y hy
        have h1 : emb y ≠ e0 := he0_not_range y
        have h2 : emb y ≠ emb yStar := fun h => hy (emb.injective h)
        have h3 : ∃ y', emb y' = emb y := ⟨y, rfl⟩
        simp only [c, h1, h2, h3, ↓reduceIte, ↓reduceDIte]
        have hch : Classical.choose h3 = y := emb.injective (Classical.choose_spec h3)
        rw [hch]
      have hc_other_ne : ∀ y ∈ H', y ≠ yStar → (c' y).1 ≠ u ∧ (c' y).1 ≠ v := by
        intro y hy hne
        refine ⟨fun hu => hne (hc'inj hy hyStar (Subtype.ext (hu.trans (by simp [hcyStar])))), (c' y).2⟩
      refine ⟨⟨by rw [Finset.card_insert_of_notMem hnot0, Finset.card_map, hcard]; omega,
        c, fun x hx => ?_, fun x₁ hx₁ x₂ hx₂ heq => ?_⟩, Finset.mem_insert_self _ _⟩
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · simp [c, hliftE0_mem]
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
          by_cases hyy : y = yStar
          · rw [hyy]
            simp [c, he0_not_range yStar, hliftU_mem]
          · rw [hc_emb y hyy]
            have h := hc'e y hy
            rw [hedge_con y, Sym2.mem_map] at h
            obtain ⟨a, ha, hat⟩ := h
            have hav : a ≠ v := by
              intro hav; subst hav
              have hcu : (c' y).1 = u := by
                have := congrArg Subtype.val hat; simpa [conMap] using this.symm
              exact (hc_other_ne y hy hyy).1 hcu
            have hac : a = (c' y).1 := by
              have := congrArg Subtype.val hat; simpa [conMap, hav] using this
            exact hac ▸ ha
      · rcases Finset.mem_insert.mp hx₁ with rfl | hx₁ <;>
        rcases Finset.mem_insert.mp hx₂ with rfl | hx₂
        · rfl
        · obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_map.mp hx₂
          simp only [c, ↓reduceIte] at heq
          by_cases hy2 : y₂ = yStar
          · subst hy2
            simp only [he0_not_range, ↓reduceIte] at heq
            exact absurd heq.symm hlift_ne
          · have h2 := hc_emb y₂ hy2
            simp only [c] at h2
            rw [h2] at heq
            have hne := hc_other_ne y₂ hy₂ hy2
            simp only [liftE0] at heq
            split_ifs at heq
            · exact absurd heq.symm hne.2
            · exact absurd heq.symm hne.1
        · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_map.mp hx₁
          simp only [c, ↓reduceIte] at heq
          by_cases hy1 : y₁ = yStar
          · subst hy1
            simp only [he0_not_range, ↓reduceIte] at heq
            exact absurd heq hlift_ne
          · have h1 := hc_emb y₁ hy1
            simp only [c] at h1
            rw [h1] at heq
            have hne := hc_other_ne y₁ hy₁ hy1
            simp only [liftE0] at heq
            split_ifs at heq
            · exact absurd heq hne.2
            · exact absurd heq hne.1
        · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_map.mp hx₁
          obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_map.mp hx₂
          by_cases hy1 : y₁ = yStar <;> by_cases hy2 : y₂ = yStar
          · subst hy1; subst hy2; rfl
          · subst hy1
            rw [hc_emb y₂ hy2] at heq
            simp only [c, he0_not_range, ↓reduceIte] at heq
            have hne := hc_other_ne y₂ hy₂ hy2
            simp only [liftU] at heq
            split_ifs at heq
            · exact absurd heq.symm hne.1
            · exact absurd heq.symm hne.2
          · subst hy2
            rw [hc_emb y₁ hy1] at heq
            simp only [c, he0_not_range, ↓reduceIte] at heq
            have hne := hc_other_ne y₁ hy₁ hy1
            simp only [liftU] at heq
            split_ifs at heq
            · exact absurd heq hne.1
            · exact absurd heq hne.2
          · rw [hc_emb y₁ hy1, hc_emb y₂ hy2] at heq
            exact congrArg emb (hc'inj hy₁ hy₂ (Subtype.ext heq))
    · intro H₁ _ H₂ _ heq
      have hnot₁ : e0 ∉ H₁.map emb := fun hm => by
        obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hm; exact he0_not_range y hy
      have hnot₂ : e0 ∉ H₂.map emb := fun hm => by
        obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hm; exact he0_not_range y hy
      have hmap : H₁.map emb = H₂.map emb := by
        have := congrArg (fun S => S.erase e0) heq
        simpa [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] using this
      exact Finset.map_injective emb hmap
    · intro H hH
      simp only [Finset.mem_filter, CSet, Finset.mem_univ, true_and, IsChoosable] at hH
      obtain ⟨⟨hcard, c, hce, hinj⟩, hmem0⟩ := hH
      let H' : Finset ({t : V // t ≠ v} ⊕ Fin (conEdge u v huv es).length) :=
        Finset.univ.filter (fun y => emb y ∈ H)
      have hmap : insert e0 (H'.map emb) = H := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_map, H', Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨y, hy, rfl⟩)
          · exact hmem0
          · exact hy
        · intro hx
          by_cases hx0 : x = e0
          · exact Or.inl hx0
          · right
            cases x with
            | inl w =>
              by_cases hwv : w = v
              · subst hwv
                refine ⟨Sum.inr (Fin.cast hlen_con.symm 0), ?_, ?_⟩ <;> simp [emb, hx]
              · exact ⟨Sum.inl ⟨w, hwv⟩, hx, rfl⟩
            | inr j =>
              cases j using Fin.cases with
              | zero => exact absurd rfl hx0
              | succ j' =>
                refine ⟨Sum.inr (Fin.cast hlen_con.symm j'.succ), ?_, ?_⟩ <;> simp [emb, hx]
      have hnot0 : e0 ∉ H'.map emb := fun hm => by
        obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hm; exact he0_not_range y hy
      have hH'card : H'.card = Fintype.card {t : V // t ≠ v} := by
        have h1 : (insert e0 (H'.map emb)).card = Fintype.card V := by rw [hmap, hcard]
        rw [Finset.card_insert_of_notMem hnot0, Finset.card_map] at h1
        omega
      refine ⟨H', ?_, hmap⟩
      simp only [CSet, Finset.mem_filter, Finset.mem_univ, true_and, IsChoosable]
      refine ⟨hH'card, fun y => conMap u v huv (c (emb y)), fun y hy => ?_, fun y₁ hy₁ y₂ hy₂ heq => ?_⟩
      · rw [hedge_con y]
        exact Sym2.mem_map.mpr ⟨c (emb y), hce (emb y) (Finset.mem_filter.mp hy).2, rfl⟩
      · have h1 := (Finset.mem_filter.mp hy₁).2
        have h2 := (Finset.mem_filter.mp hy₂).2
        have hc0 : c e0 = u ∨ c e0 = v := by
          have h := hce e0 hmem0
          simpa [e0, edgeOf] using h
        have hc_eq : c (emb y₁) = c (emb y₂) := by
          by_cases h1v : c (emb y₁) = v <;> by_cases h2v : c (emb y₂) = v
          · exact h1v.trans h2v.symm
          · have h2u : c (emb y₂) = u := by
              have := congrArg Subtype.val heq
              simpa [conMap, h1v, h2v] using this.symm
            rcases hc0 with hc0 | hc0
            · exact absurd (hinj h2 hmem0 (h2u.trans hc0.symm)) (he0_not_range y₂)
            · exact absurd (hinj h1 hmem0 (h1v.trans hc0.symm)) (he0_not_range y₁)
          · have h1u : c (emb y₁) = u := by
              have := congrArg Subtype.val heq
              simpa [conMap, h1v, h2v] using this
            rcases hc0 with hc0 | hc0
            · exact absurd (hinj h1 hmem0 (h1u.trans hc0.symm)) (he0_not_range y₁)
            · exact absurd (hinj h2 hmem0 (h2v.trans hc0.symm)) (he0_not_range y₂)
          · have := congrArg Subtype.val heq
            simpa [conMap, h1v, h2v] using this
        exact emb.injective (hinj h1 h2 hc_eq)

/-- Deletion-contraction theorem: for every finite vertex set `V` and edge list `E`,
`|LSet E| = |CSet E|`. -/
theorem card_LSet_eq_card_CSet :
    ∀ (n : ℕ) {V : Type} [Fintype V] [DecidableEq V],
      Fintype.card V = n → ∀ (E : List (Sym2 V)), (LSet E).card = (CSet E).card
  | n, V, _, _, hcardV, E => by
    induction E with
    | nil =>
      have hL : (LSet ([] : List (Sym2 V))).card = 1 := by simp [LSet]
      have hC : (CSet ([] : List (Sym2 V))).card = 1 := by
        have heq : CSet ([] : List (Sym2 V)) = {Finset.univ} := by
          ext H
          simp only [CSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            IsChoosable]
          constructor
          · rintro ⟨hc, _⟩
            apply Finset.eq_univ_of_card
            rw [hc, Fintype.card_sum, List.length_nil, Fintype.card_fin, add_zero]
          · rintro rfl
            refine ⟨by simp, fun x => match x with | Sum.inl v => v | Sum.inr j => j.elim0,
              fun x _ => by cases x with | inl v => simp [edgeOf] | inr j => exact j.elim0,
              fun x₁ _ x₂ _ h => by
                cases x₁ with
                | inl v₁ => cases x₂ with | inl v₂ => exact congrArg Sum.inl h | inr j => exact j.elim0
                | inr j => exact j.elim0⟩
        rw [heq, Finset.card_singleton]
      rw [hL, hC]
    | cons e es ih =>
      induction e using Sym2.ind with
      | _ u v =>
        by_cases huv : u = v
        · subst huv
          rw [card_LSet_loop u es, card_CSet_loop u es, ih]
          have hsub : Fintype.card {w : V // w ≠ u} < n := by
            have := card_subtype_ne u; omega
          have hrec := card_LSet_eq_card_CSet (Fintype.card {w : V // w ≠ u})
            (V := {w : V // w ≠ u}) rfl (delVert u es)
          rw [hrec]
        · rw [card_LSet_edge huv es, card_CSet_edge huv es, ih]
          have hsub : Fintype.card {t : V // t ≠ v} < n := by
            have := card_subtype_ne v; omega
          have hrec := card_LSet_eq_card_CSet (Fintype.card {t : V // t ≠ v})
            (V := {t : V // t ≠ v}) rfl (conEdge u v huv es)
          rw [hrec]

/-! ### Part 1.4: Connecting `InPF` to `LSet` via Hall's marriage theorem and concluding `a n = choosable n` -/

lemma idxOf_get_of_nodup {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup) (j : Fin l.length) :
    l.idxOf (l.get j) = j.1 := by
  have hmem : l.get j ∈ l := List.get_mem l j
  have hlt : l.idxOf (l.get j) < l.length := List.idxOf_lt_length_iff.mpr hmem
  have hget : l.get ⟨l.idxOf (l.get j), hlt⟩ = l.get j := List.getElem_idxOf hlt
  exact congrArg Fin.val ((List.nodup_iff_injective_get.mp hl) hget)

/-- All non-diagonal edges of the complete graph `K_n`. -/
def nonDiagEdges (n : ℕ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter (fun e => ¬ e.IsDiag)

lemma card_nonDiagEdges_incident (n : ℕ) (S : Finset (Fin n)) :
    ((nonDiagEdges n).filter fun e => ∃ i ∈ S, i ∈ e).card + S.card =
      n * S.card - S.card.choose 2 := by
  -- Total non-diagonal edges = n.choose 2; those disjoint from S = (n - S.card).choose 2
  have hcard_disj : ∀ T : Finset (Fin n),
      ((nonDiagEdges n).filter fun e => ∀ i ∈ e, i ∈ T).card = T.card.choose 2 := by
    intro T
    rw [← Finset.card_powersetCard 2 T]
    apply Finset.card_bij (fun e _ => Finset.univ.filter (· ∈ e))
    · intro e he
      simp only [Finset.mem_filter, nonDiagEdges, Finset.mem_univ, true_and,
        Finset.mem_powersetCard] at he ⊢
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using he.1
        refine ⟨fun i hi => he.2 i (Finset.mem_filter.mp hi).2, ?_⟩
        have hpair : Finset.univ.filter (· ∈ s(a, b)) = {a, b} := by
          ext i; simp [Sym2.mem_iff]
        rw [hpair, Finset.card_pair hab]
    · intro e₁ he₁ e₂ he₂ heq
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have h1 : Finset.univ.filter (· ∈ s(a₁, b₁)) = {a₁, b₁} := by ext i; simp [Sym2.mem_iff]
          have h2 : Finset.univ.filter (· ∈ s(a₂, b₂)) = {a₂, b₂} := by ext i; simp [Sym2.mem_iff]
          rw [h1, h2] at heq
          have ha₁ : a₁ ∈ ({a₂, b₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self a₁ {b₁}
          have hb₁ : b₁ ∈ ({a₂, b₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ hb₁
          rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl
          · simp only [Finset.mem_filter, nonDiagEdges, Finset.mem_univ, true_and,
              Sym2.mk_isDiag_iff] at he₁
            exact (he₁.1 trivial).elim
          · rfl
          · exact Sym2.eq_swap
          · simp only [Finset.mem_filter, nonDiagEdges, Finset.mem_univ, true_and,
              Sym2.mk_isDiag_iff] at he₁
            exact (he₁.1 trivial).elim
    · intro P hP
      rw [Finset.mem_powersetCard] at hP
      obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hP.2
      refine ⟨s(p, q), ?_, ?_⟩
      · simp only [Finset.mem_filter, nonDiagEdges, Finset.mem_univ, true_and,
          Sym2.mk_isDiag_iff]
        refine ⟨hpq, fun i hi => ?_⟩
        rw [Sym2.mem_iff] at hi
        rcases hi with hi | hi
        · rw [hi]; exact hP.1 (Finset.mem_insert_self p {q})
        · rw [hi]; exact hP.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
      · ext i; simp [Sym2.mem_iff]
  have htot : (nonDiagEdges n).card = n.choose 2 := by
    have h := hcard_disj Finset.univ
    simpa using h
  have hcomp : ((nonDiagEdges n).filter fun e => ∃ i ∈ S, i ∈ e).card +
      ((nonDiagEdges n).filter fun e => ¬ ∃ i ∈ S, i ∈ e).card = n.choose 2 := by
    rw [Finset.card_filter_add_card_filter_not, htot]
  have hdisj : ((nonDiagEdges n).filter fun e => ¬ ∃ i ∈ S, i ∈ e) =
      (nonDiagEdges n).filter fun e => ∀ i ∈ e, i ∈ Sᶜ := by
    ext e; simp only [Finset.mem_filter, Finset.mem_compl, not_exists, not_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun i hi hS => h2 i hS hi⟩,
      fun ⟨h1, h2⟩ => ⟨h1, fun i hS hi => h2 i hi hS⟩⟩
  rw [hdisj, hcard_disj Sᶜ, Finset.card_compl, Fintype.card_fin] at hcomp
  have hS : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
  have halg : 2 * (n.choose 2 - (n - S.card).choose 2 + S.card) =
      2 * (n * S.card - S.card.choose 2) := by
    have h1 : 2 * n.choose 2 = n * (n - 1) := by rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have h2 : 2 * (n - S.card).choose 2 = (n - S.card) * (n - S.card - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
    have h3 : 2 * S.card.choose 2 = S.card * (S.card - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
    have hle1 : (n - S.card).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le n S.card)
    have hle2 : S.card.choose 2 ≤ n * S.card := by
      have : 2 * S.card.choose 2 ≤ 2 * (n * S.card) := by
        rw [h3]
        calc S.card * (S.card - 1) ≤ S.card * n := Nat.mul_le_mul_left _ (by omega)
          _ ≤ 2 * (n * S.card) := by nlinarith
      omega
    zify [hle1, hle2, hS] at h1 h2 h3 ⊢
    cases n with
    | zero =>
      have : S.card = 0 := by omega
      simp [this]
    | succ m =>
      have hSc : S.card ≤ m + 1 := hS
      by_cases h0 : S.card = 0
      · simp [h0]
      · by_cases hfull : S.card = m + 1
        · simp [hfull] at h1 h2 h3 ⊢; linarith
        · have h1' : 2 * ((m + 1).choose 2 : ℤ) = (m + 1 : ℤ) * m := by exact_mod_cast h1
          have h2' : 2 * ((m + 1 - S.card).choose 2 : ℤ) = (m + 1 - S.card : ℤ) * (m - S.card) := by
            have : (m + 1 - S.card - 1 : ℕ) = m - S.card := by omega
            rw [this] at h2
            zify [hSc, show S.card ≤ m by omega] at h2
            exact h2
          have h3' : 2 * (S.card.choose 2 : ℤ) = (S.card : ℤ) * (S.card - 1) := by
            zify [show 1 ≤ S.card by omega] at h3
            exact h3
          push_cast at h1' h2' h3' ⊢
          nlinarith
  omega

lemma inPF_iff_mem_LSet (n : ℕ) (x : Fin n → ℤ) :
    InPF n x ↔ (∀ i, 1 ≤ x i) ∧ (fun i => (x i - 1).toNat) ∈ LSet (nonDiagEdges n).toList := by
  let E := (nonDiagEdges n).toList
  have hnodup : E.Nodup := Finset.nodup_toList _
  have hmemE : ∀ e, e ∈ E ↔ e ∈ nonDiagEdges n := fun e => Finset.mem_toList
  constructor
  · intro hx
    refine ⟨hx.1, ?_⟩
    let d : Fin n → ℕ := fun i => (x i - 1).toNat
    let A : Finset ((i : Fin n) × ℕ) := Finset.univ.sigma (fun i => Finset.range (d i))
    let t : ((i : Fin n) × ℕ) → Finset (Sym2 (Fin n)) :=
      fun p => (nonDiagEdges n).filter (fun e => p.1 ∈ e)
    have hhall : ∀ U ⊆ A, U.card ≤ (U.biUnion t).card := by
      intro U hU
      let S : Finset (Fin n) := U.image Sigma.fst
      have hU_sub : U ⊆ S.sigma (fun i => Finset.range (d i)) := by
        intro p hp
        have hpA := hU hp
        rw [Finset.mem_sigma] at hpA ⊢
        exact ⟨Finset.mem_image_of_mem Sigma.fst hp, hpA.2⟩
      have hU_card : U.card ≤ ∑ i ∈ S, d i := by
        calc U.card ≤ (S.sigma (fun i => Finset.range (d i))).card := Finset.card_le_card hU_sub
          _ = ∑ i ∈ S, (Finset.range (d i)).card := Finset.card_sigma _ _
          _ = ∑ i ∈ S, d i := by simp
      have hbiU : U.biUnion t = (nonDiagEdges n).filter (fun e => ∃ i ∈ S, i ∈ e) := by
        ext e
        simp only [Finset.mem_biUnion, t, Finset.mem_filter, S, Finset.mem_image]
        constructor
        · rintro ⟨p, hpU, he, hpe⟩
          exact ⟨he, p.1, ⟨p, hpU, rfl⟩, hpe⟩
        · rintro ⟨he, i, ⟨p, hpU, rfl⟩, hpe⟩
          exact ⟨p, hpU, he, hpe⟩
      rw [hbiU]
      have hinc := card_nonDiagEdges_incident n S
      have hpf := hx.2 S
      have hsum_d : (∑ i ∈ S, d i : ℤ) + S.card = ∑ i ∈ S, x i := by
        have h1 : ∑ i ∈ S, ((d i : ℤ) + 1) = ∑ i ∈ S, x i := by
          apply Finset.sum_congr rfl
          intro i _
          have := hx.1 i
          simp only [d]; omega
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
        simpa using h1
      have hS_le : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
      have hch_le : S.card.choose 2 ≤ n * S.card := by
        have : 2 * S.card.choose 2 ≤ 2 * (n * S.card) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
          calc S.card * (S.card - 1) ≤ S.card * n := Nat.mul_le_mul_left _ (by omega)
            _ ≤ 2 * (n * S.card) := by nlinarith
        omega
      have hpf' : ∑ i ∈ S, d i + S.card ≤ n * S.card - S.card.choose 2 := by
        have hpfZ : (∑ i ∈ S, x i : ℤ) ≤ (n : ℤ) * S.card - S.card.choose 2 := hpf
        zify [hch_le]
        linarith
      omega
    have hhall_sub : ∀ s : Finset {p // p ∈ A}, s.card ≤ (s.biUnion (fun p => t p.1)).card := by
      intro s
      let U : Finset ((i : Fin n) × ℕ) := s.map ⟨Subtype.val, Subtype.val_injective⟩
      have hU_sub : U ⊆ A := fun p hp => by
        obtain ⟨⟨q, hq⟩, _, rfl⟩ := Finset.mem_map.mp hp; exact hq
      have hcardU : U.card = s.card := Finset.card_map _
      have hbiU : U.biUnion t = s.biUnion (fun p => t p.1) := by
        ext e; simp [U]
      rw [← hcardU, ← hbiU]
      exact hhall U hU_sub
    obtain ⟨f₀, hf₀inj, hf₀t⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective (fun p : {p // p ∈ A} => t p.1)).mp hhall_sub
    -- Build `assign : Fin E.length → Option (Fin n)` from the injection `f₀ : {p // p ∈ A} → nonDiagEdges n`
    classical
    rw [mem_LSet_iff E]
    let assign : Fin E.length → Option (Fin n) := fun j =>
      if h : ∃ p : {p // p ∈ A}, f₀ p = E.get j then some (Classical.choose h).1.1 else none
    refine ⟨assign, fun j u hu => ?_, ?_⟩
    · simp only [assign] at hu
      split_ifs at hu with h
      · have hch := Classical.choose_spec h
        have hmem := (Finset.mem_filter.mp (hf₀t (Classical.choose h))).2
        have hu_eq : (Classical.choose h).1.1 = u := Option.some.inj hu
        rw [hch] at hmem
        rwa [← hu_eq]
    · ext i
      rw [Finset.sum_apply]
      have hcnt : (∑ j : Fin E.length,
          (match assign j with | none => (0 : Fin n → ℕ) | some u => Pi.single u 1) i) =
          (Finset.univ.filter fun j : Fin E.length => assign j = some i).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        cases h : assign j with
        | none => simp
        | some u =>
          by_cases hui : u = i
          · subst hui; simp
          · simp [Ne.symm hui, hui]
      change d i = _
      rw [← Finset.card_range (d i)]
      trans (Finset.univ.filter fun j : Fin E.length => assign j = some i).card
      · apply Finset.card_bij (fun k hk =>
          ⟨E.idxOf (f₀ ⟨⟨i, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ i, hk⟩⟩),
            List.idxOf_lt_length_iff.mpr ((hmemE _).mpr
              (Finset.mem_filter.mp (hf₀t ⟨⟨i, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ i, hk⟩⟩)).1)⟩)
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, assign]
          let pk : {p // p ∈ A} := ⟨⟨i, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ i, hk⟩⟩
          have hfmem : f₀ pk ∈ E := (hmemE _).mpr (Finset.mem_filter.mp (hf₀t pk)).1
          have hget : E.get ⟨E.idxOf (f₀ pk), List.idxOf_lt_length_iff.mpr hfmem⟩ = f₀ pk :=
            List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hfmem)
          have hex : ∃ p : {p // p ∈ A}, f₀ p = E.get ⟨E.idxOf (f₀ pk), List.idxOf_lt_length_iff.mpr hfmem⟩ :=
            ⟨pk, hget.symm⟩
          rw [dif_pos hex]
          have hch := Classical.choose_spec hex
          have hpeq : Classical.choose hex = pk := hf₀inj (hch.trans hget)
          rw [hpeq]
        · intro k₁ hk₁ k₂ hk₂ heq
          let pk₁ : {p // p ∈ A} := ⟨⟨i, k₁⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ i, hk₁⟩⟩
          let pk₂ : {p // p ∈ A} := ⟨⟨i, k₂⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ i, hk₂⟩⟩
          have hf₁ : f₀ pk₁ ∈ E := (hmemE _).mpr (Finset.mem_filter.mp (hf₀t pk₁)).1
          have hf₂ : f₀ pk₂ ∈ E := (hmemE _).mpr (Finset.mem_filter.mp (hf₀t pk₂)).1
          have hval := congrArg Fin.val heq
          have hfeq : f₀ pk₁ = f₀ pk₂ := by
            rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hf₁),
              ← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hf₂)]
            congr 1
          have hpeq := hf₀inj hfeq
          exact congrArg (fun p : {p // p ∈ A} => p.1.2) hpeq
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, assign] at hj
          split_ifs at hj with hex
          · have hch := Classical.choose_spec hex
            have hi_eq : (Classical.choose hex).1.1 = i := Option.some.inj hj
            have hk_mem : (Classical.choose hex).1.2 ∈ Finset.range (d i) := by
              have := (Finset.mem_sigma.mp (Classical.choose hex).2).2
              rwa [hi_eq] at this
            refine ⟨(Classical.choose hex).1.2, hk_mem, ?_⟩
            have hp_eq : (⟨⟨i, (Classical.choose hex).1.2⟩,
                Finset.mem_sigma.mpr ⟨Finset.mem_univ i, hk_mem⟩⟩ : {p // p ∈ A}) =
                Classical.choose hex :=
              Subtype.ext (Sigma.ext hi_eq.symm (by simp))
            apply Fin.ext
            dsimp only
            rw [hp_eq, hch]
            exact idxOf_get_of_nodup hnodup j
      · rw [← hcnt]
        apply Finset.sum_congr rfl
        intro j _
        cases assign j with
        | none => rfl
        | some u => simp [Pi.single_apply]
  · rintro ⟨hge1, hd⟩
    refine ⟨hge1, fun S => ?_⟩
    obtain ⟨assign, hvalid, hxeq⟩ := (mem_LSet_iff E _).mp hd
    have hsum_nat : ∑ i ∈ S, (x i - 1).toNat ≤
        ((nonDiagEdges n).filter fun e => ∃ i ∈ S, i ∈ e).card := by
      have h1 : ∑ i ∈ S, (x i - 1).toNat =
          ∑ j : Fin E.length, ∑ i ∈ S,
            (match assign j with | none => (0 : Fin n → ℕ) | some u => Pi.single u 1) i := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        have := congrFun hxeq i
        rw [this, Finset.sum_apply]
        apply Finset.sum_congr rfl
        intro j _
        cases assign j with
        | none => rfl
        | some u => simp [Pi.single_apply]
      rw [h1]
      have hle_filter : (∑ j : Fin E.length, ∑ i ∈ S,
            (match assign j with | none => (0 : Fin n → ℕ) | some u => Pi.single u 1) i) ≤
          (Finset.univ.filter fun j : Fin E.length => ∃ i ∈ S, i ∈ E.get j).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        apply Finset.sum_le_sum
        intro j _
        cases h : assign j with
        | none => simp
        | some u =>
          by_cases huS : u ∈ S
          · have hex : ∃ i ∈ S, i ∈ E.get j := ⟨u, huS, hvalid j u h⟩
            rw [if_pos hex]
            have hsum_single : ∑ i ∈ S, (Pi.single u 1 : Fin n → ℕ) i = 1 := by
              rw [← Finset.add_sum_erase _ _ huS]
              simp only [Pi.single_eq_same]
              have h0 : ∑ i ∈ S.erase u, (Pi.single u 1 : Fin n → ℕ) i = 0 :=
                Finset.sum_eq_zero fun i hi => by simp [Pi.single_apply, Finset.ne_of_mem_erase hi]
              rw [h0, add_zero]
            exact le_of_eq hsum_single
          · have h0 : ∑ i ∈ S, (Pi.single u 1 : Fin n → ℕ) i = 0 :=
              Finset.sum_eq_zero fun i hi => by
                have hui : i ≠ u := fun heq => huS (heq ▸ hi)
                simp [Pi.single_apply, hui]
            rw [h0]; exact Nat.zero_le _
      have hcard_eq : (Finset.univ.filter fun j : Fin E.length => ∃ i ∈ S, i ∈ E.get j).card =
          ((nonDiagEdges n).filter fun e => ∃ i ∈ S, i ∈ e).card := by
        apply Finset.card_bij (fun j _ => E.get j)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨(hmemE _).mp (List.get_mem E j), hj⟩
        · intro j₁ _ j₂ _ heq
          exact (List.nodup_iff_injective_get.mp hnodup) heq
        · intro e he
          simp only [Finset.mem_filter] at he
          have heE : e ∈ E := (hmemE e).mpr he.1
          refine ⟨⟨E.idxOf e, List.idxOf_lt_length_iff.mpr heE⟩, ?_,
            List.getElem_idxOf (List.idxOf_lt_length_iff.mpr heE)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [show E.get ⟨E.idxOf e, List.idxOf_lt_length_iff.mpr heE⟩ = e from
            List.getElem_idxOf (List.idxOf_lt_length_iff.mpr heE)]
          exact he.2
      omega
    have hinc := card_nonDiagEdges_incident n S
    have hsum_x : (∑ i ∈ S, x i : ℤ) = (∑ i ∈ S, (x i - 1).toNat : ℤ) + S.card := by
      have h1 : ∑ i ∈ S, x i = ∑ i ∈ S, (((x i - 1).toNat : ℤ) + 1) := by
        apply Finset.sum_congr rfl
        intro i _
        have := hge1 i
        omega
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hS_le : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
    have hch_le : S.card.choose 2 ≤ n * S.card := by
      have : 2 * S.card.choose 2 ≤ 2 * (n * S.card) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
        calc S.card * (S.card - 1) ≤ S.card * n := Nat.mul_le_mul_left _ (by omega)
          _ ≤ 2 * (n * S.card) := by nlinarith
      omega
    rw [hsum_x]
    simp only [pfBound]
    have hnat : ∑ i ∈ S, (x i - 1).toNat + S.card ≤ n * S.card - S.card.choose 2 := by omega
    zify [hch_le] at hnat
    exact_mod_cast hnat

/-- Part 1 of OEIS A333331: `a n = choosable n` for all `n ≥ 1` (in fact for all `n`). -/
theorem a_eq_choosable (n : ℕ) : a n = choosable n := by
  rw [a_eq_ncard_inPF]
  let E := (nonDiagEdges n).toList
  have hnodup : E.Nodup := Finset.nodup_toList _
  have hmemE : ∀ e, e ∈ E ↔ e ∈ nonDiagEdges n := fun e => Finset.mem_toList
  -- Step 1: `Set.ncard {x | InPF n x} = (LSet E).card`
  have h1 : Set.ncard {x : Fin n → ℤ | InPF n x} = (LSet E).card := by
    rw [← Set.ncard_coe_finset (LSet E)]
    symm
    apply Set.ncard_congr (fun d _ => fun i => (d i : ℤ) + 1)
    · intro d hd
      rw [Finset.mem_coe] at hd
      rw [Set.mem_setOf_eq, inPF_iff_mem_LSet]
      refine ⟨fun i => by omega, ?_⟩
      convert hd using 1
      ext i; simp
    · intro d₁ _ d₂ _ heq
      ext i
      have := congrFun heq i
      omega
    · intro x hx
      rw [Set.mem_setOf_eq, inPF_iff_mem_LSet] at hx
      refine ⟨fun i => (x i - 1).toNat, Finset.mem_coe.mpr hx.2, ?_⟩
      ext i
      dsimp only
      have := hx.1 i
      omega
  -- Step 2: `(CSet E).card = choosable n`
  have h2 : (CSet E).card = choosable n := by
    unfold choosable
    rw [← Set.ncard_coe_finset (CSet E)]
    let φ : Fin n ⊕ Fin E.length ≃ Sym2 (Fin n) :=
      { toFun := edgeOf E
        invFun := fun e =>
          if h : e.IsDiag then Sum.inl e.out.1
          else Sum.inr ⟨E.idxOf e, List.idxOf_lt_length_iff.mpr ((hmemE e).mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩))⟩
        left_inv := fun x => by
          cases x with
          | inl v =>
            simp only [edgeOf, Sym2.mk_isDiag_iff, ↓reduceDIte]
            have hq : s(s(v, v).out.1, s(v, v).out.2) = s(v, v) := Quot.out_eq s(v, v)
            have hm : s(v, v).out.1 ∈ s(s(v, v).out.1, s(v, v).out.2) := Sym2.mem_mk_left _ _
            rw [hq] at hm
            have h1 : s(v, v).out.1 = v := by simpa using hm
            rw [h1]
          | inr j =>
            have hnd : ¬ (E.get j).IsDiag :=
              (Finset.mem_filter.mp ((hmemE _).mp (List.get_mem E j))).2
            simp only [edgeOf, hnd, ↓reduceDIte, Sum.inr.injEq]
            exact Fin.ext (idxOf_get_of_nodup hnodup j)
        right_inv := fun e => by
          by_cases h : e.IsDiag
          · simp only [h, ↓reduceDIte, edgeOf]
            have hq : s(e.out.1, e.out.2) = e := Quot.out_eq e
            have h1 : e.out.1 = e.out.2 := by
              rw [← hq, Sym2.mk_isDiag_iff] at h
              exact h
            rw [← h1] at hq
            exact hq
          · simp only [h, ↓reduceDIte, edgeOf]
            exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((hmemE e).mpr
              (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩))) }
    apply Set.ncard_congr (fun H _ => H.map φ.toEmbedding)
    · intro H hH
      simp only [Finset.mem_coe, CSet, Finset.mem_filter, Finset.mem_univ, true_and,
        IsChoosable, Fintype.card_fin] at hH
      obtain ⟨hcard, c, hce, hinj⟩ := hH
      refine ⟨by rw [Finset.card_map, hcard], c ∘ φ.symm, fun e he => ?_, fun e₁ he₁ e₂ he₂ heq => ?_⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp he
        change c (φ.symm (φ x)) ∈ edgeOf E x
        rw [Equiv.symm_apply_apply]
        exact hce x hx
      · obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp he₁
        obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_map.mp he₂
        simp only [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply] at heq
        exact congrArg φ (hinj hx₁ hx₂ heq)
    · intro H₁ _ H₂ _ heq
      exact Finset.map_injective φ.toEmbedding heq
    · intro F hF
      obtain ⟨hcard, c, hce, hinj⟩ := hF
      refine ⟨F.map φ.symm.toEmbedding, ?_, ?_⟩
      · simp only [Finset.mem_coe, CSet, Finset.mem_filter, Finset.mem_univ, true_and,
          IsChoosable, Fintype.card_fin]
        refine ⟨by rw [Finset.card_map, hcard], c ∘ φ, fun x hx => ?_, fun x₁ hx₁ x₂ hx₂ heq => ?_⟩
        · obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hx
          change c (φ (φ.symm e)) ∈ φ (φ.symm e)
          rw [Equiv.apply_symm_apply]
          exact hce e he
        · obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_map.mp hx₁
          obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_map.mp hx₂
          simp only [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply] at heq
          exact congrArg φ.symm (hinj he₁ he₂ heq)
      · ext e
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨x, ⟨e', he', rfl⟩, rfl⟩
          simpa using he'
        · intro he
          exact ⟨φ.symm e, ⟨e, he, rfl⟩, Equiv.apply_symm_apply φ e⟩
  rw [h1, card_LSet_eq_card_CSet n (Fintype.card_fin n) E, h2]

/-! ### Part 2.1: Formal power series ODE and e.g.f. lemmas -/

open PowerSeries in
/-- Exponential generating function `∑ f(n) X^n / n!` over `ℚ`. -/
noncomputable def egf (f : ℕ → ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (f n : ℚ) / (Nat.factorial n : ℚ)

open PowerSeries in
lemma coeff_egf (f : ℕ → ℕ) (n : ℕ) :
    coeff n (egf f) = (f n : ℚ) / (Nat.factorial n : ℚ) :=
  coeff_mk n _

open PowerSeries in
lemma constantCoeff_egf (f : ℕ → ℕ) :
    constantCoeff (egf f) = (f 0 : ℚ) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_egf]
  simp

open PowerSeries in
lemma ode_unique {f g P : PowerSeries ℚ}
    (hf : d⁄dX ℚ f = P * f) (hg : d⁄dX ℚ g = P * g)
    (h0 : constantCoeff f = constantCoeff g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simpa [coeff_zero_eq_constantCoeff] using h0
    | succ m =>
      have h1 : coeff m (d⁄dX ℚ f) = coeff m (P * f) := congrArg (coeff m) hf
      have h2 : coeff m (d⁄dX ℚ g) = coeff m (P * g) := congrArg (coeff m) hg
      rw [coeff_derivative] at h1 h2
      have hmul : coeff m (P * f) = coeff m (P * g) := by
        rw [coeff_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        dsimp only
        rw [ih (m - k) (by omega)]
      have heq : coeff (m + 1) f * (m + 1 : ℚ) = coeff (m + 1) g * (m + 1 : ℚ) := by
        have h1' : coeff (m + 1) f * ((m + 1 : ℕ) : ℚ) = coeff m (P * f) := by
          simpa [mul_comm] using h1
        have h2' : coeff (m + 1) g * ((m + 1 : ℕ) : ℚ) = coeff m (P * g) := by
          simpa [mul_comm] using h2
        push_cast at h1' h2'
        rw [h1', hmul, ← h2']
      exact mul_right_cancel₀ (by positivity : (m + 1 : ℚ) ≠ 0) heq

open PowerSeries in
lemma subst_exp_ode {g : PowerSeries ℚ} (hg0 : constantCoeff g = 0) :
    constantCoeff (PowerSeries.subst g (exp ℚ)) = 1 ∧
      d⁄dX ℚ (PowerSeries.subst g (exp ℚ)) = d⁄dX ℚ g * PowerSeries.subst g (exp ℚ) := by
  have hsub : HasSubst g := HasSubst.of_constantCoeff_zero hg0
  refine ⟨?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' hsub]
    rw [finsum_eq_single _ 0]
    · simp
    · intro m hm
      cases m with
      | zero => exact absurd rfl hm
      | succ m =>
        rw [pow_succ, coeff_zero_eq_constantCoeff, map_mul, hg0]; simp
  · rw [derivative_subst hsub, derivative_exp, mul_comm]

open PowerSeries in
lemma egf_ode_of_rec {f g : ℕ → ℕ}
    (hrec : ∀ n, f (n + 1) = ∑ k ∈ Finset.range (n + 1), n.choose k * g (k + 1) * f (n - k)) :
    d⁄dX ℚ (egf f) = d⁄dX ℚ (egf g) * egf f := by
  ext n
  rw [coeff_derivative, coeff_egf, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hfac : ((Nat.factorial (n + 1) : ℕ) : ℚ) = (n + 1 : ℚ) * (Nat.factorial n : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hlhs : ((f (n + 1) : ℚ) / (Nat.factorial (n + 1) : ℚ)) * ((n : ℚ) + 1) =
      (f (n + 1) : ℚ) / (Nat.factorial n : ℚ) := by
    rw [hfac]
    have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have hfn : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp
  rw [hlhs, hrec n, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [coeff_derivative, coeff_egf, coeff_egf]
  have hck : ((k + 1 : ℕ) : ℚ) * ((g (k + 1) : ℚ) / (Nat.factorial (k + 1) : ℚ)) =
      (g (k + 1) : ℚ) / (Nat.factorial k : ℚ) := by
    rw [Nat.factorial_succ]; push_cast
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    have hfk : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp
  have hck' : (g (k + 1) : ℚ) / (Nat.factorial (k + 1) : ℚ) * ((k : ℚ) + 1) =
      (g (k + 1) : ℚ) / (Nat.factorial k : ℚ) := by
    rw [mul_comm]; simpa using hck
  rw [hck']
  have hch : (n.choose k : ℚ) * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ) =
      (Nat.factorial n : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ hk)
  have hfn : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfk : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfnk : (Nat.factorial (n - k) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  push_cast
  field_simp
  linear_combination (g (k + 1) : ℚ) * (f (n - k) : ℚ) * hch

open PowerSeries in
lemma egf_mul_of_rec {h f g : ℕ → ℕ}
    (hrec : ∀ n, h n = ∑ k ∈ Finset.range (n + 1), n.choose k * f k * g (n - k)) :
    egf h = egf f * egf g := by
  ext n
  rw [coeff_egf, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    hrec n, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [coeff_egf, coeff_egf]
  have hch : (n.choose k : ℚ) * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ) =
      (Nat.factorial n : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ hk)
  have hfn : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfk : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfnk : (Nat.factorial (n - k) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  push_cast
  field_simp
  linear_combination (f k : ℚ) * (g (n - k) : ℚ) * hch

open PowerSeries in
lemma coeff_subst_congr {f g h : PowerSeries ℚ} (n : ℕ)
    (hf0 : constantCoeff f = 0) (hg0 : constantCoeff g = 0)
    (heq : ∀ k ≤ n, coeff k f = coeff k g) :
    coeff n (PowerSeries.subst f h) = coeff n (PowerSeries.subst g h) := by
  have hsf : HasSubst f := HasSubst.of_constantCoeff_zero hf0
  have hsg : HasSubst g := HasSubst.of_constantCoeff_zero hg0
  have hpow : ∀ m k, k ≤ n → coeff k (f ^ m) = coeff k (g ^ m) := by
    intro m
    induction m with
    | zero => intro k _; simp
    | succ m ihm =>
      intro k hk
      rw [pow_succ, pow_succ, coeff_mul, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      dsimp only
      rw [ihm j (by omega), heq (k - j) (by omega)]
  rw [coeff_subst' hsf, coeff_subst' hsg]
  refine finsum_congr fun m => ?_
  rw [hpow m n le_rfl]

open PowerSeries in
lemma egf_unique_tree {T₁ T₂ : PowerSeries ℚ}
    (h0₁ : constantCoeff T₁ = 0) (h1 : T₁ = X * PowerSeries.subst T₁ (exp ℚ))
    (h0₂ : constantCoeff T₂ = 0) (h2 : T₂ = X * PowerSeries.subst T₂ (exp ℚ)) :
    T₁ = T₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa [coeff_zero_eq_constantCoeff] using h0₁.trans h0₂.symm
    | succ m =>
      rw [h1, h2, coeff_succ_X_mul, coeff_succ_X_mul]
      exact coeff_subst_congr m h0₁ h0₂ (fun k hk => ih k (by omega))

/-! ### Part 2.2: Rooted tree functions, rooted forest functions, and sequences -/

/-- A function `p : V → V` representing a rooted labeled tree (unique fixed point `r`, all orbits reach `r`). -/
def IsRootedTreeFn {V : Type*} (p : V → V) : Prop :=
  ∃ r : V, p r = r ∧ ∀ v : V, ∃ k : ℕ, p^[k] v = r

/-- A function `p : V → V` representing a rooted labeled forest (every orbit reaches a fixed point). -/
def IsRootedForestFn {V : Type*} (p : V → V) : Prop :=
  ∀ v : V, ∃ k : ℕ, p (p^[k] v) = p^[k] v

/-- Number of rooted labeled trees on `Fin n`. -/
noncomputable def rTree (n : ℕ) : ℕ :=
  Set.ncard {p : Fin n → Fin n | IsRootedTreeFn p}

/-- Number of rooted labeled forests on `Fin n`. -/
noncomputable def rForest (n : ℕ) : ℕ :=
  Set.ncard {p : Fin n → Fin n | IsRootedForestFn p}

lemma rTree_zero : rTree 0 = 0 := by
  unfold rTree
  have : {p : Fin 0 → Fin 0 | IsRootedTreeFn p} = ∅ := by
    ext p; simp [IsRootedTreeFn]
  rw [this, Set.ncard_empty]

lemma rForest_zero : rForest 0 = 1 := by
  unfold rForest
  have : {p : Fin 0 → Fin 0 | IsRootedForestFn p} = {Fin.elim0} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro _; ext x; exact x.elim0
    · rintro rfl; intro x; exact x.elim0
  rw [this, Set.ncard_singleton]

lemma iterate_fixed {V : Type*} {p : V → V} {r : V} (hr : p r = r) :
    ∀ k : ℕ, p^[k] r = r
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply, hr, iterate_fixed hr k]

lemma rootedTreeFn_unique_root {V : Type*} {p : V → V} {r₁ r₂ : V}
    (hr₁ : p r₁ = r₁) (h₁ : ∀ v, ∃ k, p^[k] v = r₁)
    (hr₂ : p r₂ = r₂) : r₁ = r₂ := by
  obtain ⟨k, hk⟩ := h₁ r₂
  rw [iterate_fixed hr₂ k] at hk
  exact hk.symm

lemma rootedForestFn_unique_fix {V : Type*} {p : V → V} {v r₁ r₂ : V}
    {k₁ k₂ : ℕ} (h₁ : p^[k₁] v = r₁) (hf₁ : p r₁ = r₁)
    (h₂ : p^[k₂] v = r₂) (hf₂ : p r₂ = r₂) : r₁ = r₂ := by
  have hge : ∀ k ≥ k₁, p^[k] v = r₁ := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm, Function.iterate_add_apply, h₁, iterate_fixed hf₁ d]
  have hge2 : ∀ k ≥ k₂, p^[k] v = r₂ := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm, Function.iterate_add_apply, h₂, iterate_fixed hf₂ d]
  exact (hge (max k₁ k₂) (le_max_left _ _)).symm.trans (hge2 (max k₁ k₂) (le_max_right _ _))

lemma ncard_rootedTreeFn_congr {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W) :
    Set.ncard {p : V → V | IsRootedTreeFn p} = Set.ncard {p : W → W | IsRootedTreeFn p} := by
  apply Set.ncard_congr (fun p _ => e ∘ p ∘ e.symm)
  · rintro p ⟨r, hr, hreach⟩
    refine ⟨e r, by simp [hr], fun w => ?_⟩
    obtain ⟨k, hk⟩ := hreach (e.symm w)
    refine ⟨k, ?_⟩
    have hiter : ∀ m (x : W), (e ∘ p ∘ e.symm)^[m] x = e (p^[m] (e.symm x)) := by
      intro m
      induction m with
      | zero => intro x; simp
      | succ m ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp
    rw [hiter, hk]
  · intro p₁ _ p₂ _ heq
    ext v
    have h := congrFun heq (e v)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at h
    exact e.injective h
  · rintro q ⟨r, hr, hreach⟩
    refine ⟨e.symm ∘ q ∘ e, ⟨e.symm r, by simp [hr], fun v => ?_⟩, ?_⟩
    · obtain ⟨k, hk⟩ := hreach (e v)
      refine ⟨k, ?_⟩
      have hiter : ∀ m (x : V), (e.symm ∘ q ∘ e)^[m] x = e.symm (q^[m] (e x)) := by
        intro m
        induction m with
        | zero => intro x; simp
        | succ m ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp
      rw [hiter, hk]
    · ext w; simp

lemma ncard_rootedForestFn_congr {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W) :
    Set.ncard {p : V → V | IsRootedForestFn p} = Set.ncard {p : W → W | IsRootedForestFn p} := by
  apply Set.ncard_congr (fun p _ => e ∘ p ∘ e.symm)
  · intro p hp w
    obtain ⟨k, hk⟩ := hp (e.symm w)
    refine ⟨k, ?_⟩
    have hiter : ∀ m (x : W), (e ∘ p ∘ e.symm)^[m] x = e (p^[m] (e.symm x)) := by
      intro m
      induction m with
      | zero => intro x; simp
      | succ m ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp
    rw [hiter]; simp [hk]
  · intro p₁ _ p₂ _ heq
    ext v
    have h := congrFun heq (e v)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at h
    exact e.injective h
  · intro q hq
    refine ⟨e.symm ∘ q ∘ e, fun v => ?_, by ext w; simp⟩
    obtain ⟨k, hk⟩ := hq (e v)
    refine ⟨k, ?_⟩
    have hiter : ∀ m (x : V), (e.symm ∘ q ∘ e)^[m] x = e.symm (q^[m] (e x)) := by
      intro m
      induction m with
      | zero => intro x; simp
      | succ m ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp
    rw [hiter]; simp [hk]

lemma rTree_succ (n : ℕ) : rTree (n + 1) = (n + 1) * rForest n := by
  classical
  unfold rTree rForest
  -- Partition rooted trees on `Fin (n + 1)` by their unique root `r : Fin (n + 1)`
  let TSet : Finset (Fin (n + 1) → Fin (n + 1)) :=
    Finset.univ.filter IsRootedTreeFn
  have hTSet : (TSet : Set (Fin (n + 1) → Fin (n + 1))) = {p | IsRootedTreeFn p} := by
    ext p; simp [TSet]
  rw [← hTSet, Set.ncard_coe_finset]
  let rootOf : (Fin (n + 1) → Fin (n + 1)) → Fin (n + 1) := fun p =>
    if h : ∃ r, p r = r then Classical.choose h else 0
  rw [Finset.card_eq_sum_card_fiberwise (f := rootOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hfiber : ∀ r : Fin (n + 1),
      (TSet.filter fun p => rootOf p = r).card = Set.ncard {q : Fin n → Fin n | IsRootedForestFn q} := by
    intro r
    have hcard_ne : Fintype.card {v : Fin (n + 1) // v ≠ r} = n := by
      have := card_subtype_ne r
      rw [Fintype.card_fin] at this; omega
    let eV : {v : Fin (n + 1) // v ≠ r} ≃ Fin n := Fintype.equivFinOfCardEq hcard_ne
    rw [← ncard_rootedForestFn_congr eV]
    let FSet : Finset ({v : Fin (n + 1) // v ≠ r} → {v : Fin (n + 1) // v ≠ r}) :=
      Finset.univ.filter IsRootedForestFn
    have hFSet : (FSet : Set ({v : Fin (n + 1) // v ≠ r} → {v : Fin (n + 1) // v ≠ r})) =
        {q | IsRootedForestFn q} := by ext q; simp [FSet]
    rw [← hFSet, Set.ncard_coe_finset]
    -- Bijection between rooted trees with root `r` and rooted forests on `{v // v ≠ r}`
    apply Finset.card_bij (fun p _ v => if h : p v.1 = r then v else ⟨p v.1, h⟩)
    · intro p hp
      simp only [Finset.mem_filter, TSet, Finset.mem_univ, true_and] at hp
      obtain ⟨⟨r₀, hr₀, hreach⟩, hroot⟩ := hp
      have hr_eq : r₀ = r := by
        have hex : ∃ x, p x = x := ⟨r₀, hr₀⟩
        have hch := Classical.choose_spec hex
        have h1 : r₀ = Classical.choose hex := rootedTreeFn_unique_root hr₀ hreach hch
        have h2 : Classical.choose hex = r := by simpa [rootOf, hex] using hroot
        exact h1.trans h2
      subst hr_eq
      simp only [FSet, Finset.mem_filter, Finset.mem_univ, true_and, IsRootedForestFn]
      intro v
      let q : {w : Fin (n + 1) // w ≠ r₀} → {w : Fin (n + 1) // w ≠ r₀} :=
        fun w => if h : p w.1 = r₀ then w else ⟨p w.1, h⟩
      -- By induction on `k` with `p^[k] v.1 = r₀`, `q` reaches a fixed point
      obtain ⟨k, hk⟩ := hreach v.1
      have hreach_q : ∀ m (w : {x : Fin (n + 1) // x ≠ r₀}), p^[m] w.1 = r₀ →
          ∃ j, q (q^[j] w) = q^[j] w := by
        intro m
        induction m with
        | zero => intro w hw; exact absurd hw w.2
        | succ m ihm =>
          intro w hw
          by_cases hpw : p w.1 = r₀
          · exact ⟨0, by simp [q, hpw]⟩
          · have hqw : q w = ⟨p w.1, hpw⟩ := by simp [q, hpw]
            obtain ⟨j, hj⟩ := ihm ⟨p w.1, hpw⟩ (by rwa [Function.iterate_succ_apply] at hw)
            exact ⟨j + 1, by rw [Function.iterate_succ_apply, hqw]; exact hj⟩
      exact hreach_q k v hk
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, TSet, Finset.mem_univ, true_and] at hp₁ hp₂
      have hfix : ∀ p, IsRootedTreeFn p → rootOf p = r → p r = r := by
        intro p ⟨r₀, hr₀, hreach⟩ hroot
        have hex : ∃ x, p x = x := ⟨r₀, hr₀⟩
        have h1 : r₀ = Classical.choose hex := rootedTreeFn_unique_root hr₀ hreach (Classical.choose_spec hex)
        have h2 : Classical.choose hex = r := by simpa [rootOf, hex] using hroot
        rw [← h2, ← h1]; exact hr₀
      funext v
      by_cases hvr : v = r
      · subst hvr; rw [hfix p₁ hp₁.1 hp₁.2, hfix p₂ hp₂.1 hp₂.2]
      · have h := congrFun heq ⟨v, hvr⟩
        by_cases h1 : p₁ v = r <;> by_cases h2 : p₂ v = r
        · exact h1.trans h2.symm
        · simp only [h1, h2, ↓reduceDIte] at h
          have hp2v : p₂ v = v := congrArg Subtype.val h.symm
          obtain ⟨r₂, hr₂, hreach₂⟩ := hp₂.1
          have hv_eq : r₂ = v := rootedTreeFn_unique_root hr₂ hreach₂ hp2v
          have hr2_eq : r₂ = r := by
            have hex : ∃ x, p₂ x = x := ⟨r₂, hr₂⟩
            have h1' : r₂ = Classical.choose hex := rootedTreeFn_unique_root hr₂ hreach₂ (Classical.choose_spec hex)
            have h2' : Classical.choose hex = r := by simpa [rootOf, hex] using hp₂.2
            exact h1'.trans h2'
          exact absurd (hv_eq.symm.trans hr2_eq) hvr
        · simp only [h1, h2, ↓reduceDIte] at h
          have hp1v : p₁ v = v := congrArg Subtype.val h
          obtain ⟨r₁, hr₁, hreach₁⟩ := hp₁.1
          have hv_eq : r₁ = v := rootedTreeFn_unique_root hr₁ hreach₁ hp1v
          have hr1_eq : r₁ = r := by
            have hex : ∃ x, p₁ x = x := ⟨r₁, hr₁⟩
            have h1' : r₁ = Classical.choose hex := rootedTreeFn_unique_root hr₁ hreach₁ (Classical.choose_spec hex)
            have h2' : Classical.choose hex = r := by simpa [rootOf, hex] using hp₁.2
            exact h1'.trans h2'
          exact absurd (hv_eq.symm.trans hr1_eq) hvr
        · simp only [h1, h2, ↓reduceDIte] at h
          exact congrArg Subtype.val h
    · intro q hq
      simp only [FSet, Finset.mem_filter, Finset.mem_univ, true_and, IsRootedForestFn] at hq
      let p : Fin (n + 1) → Fin (n + 1) := fun v =>
        if h : v = r then r
        else if q ⟨v, h⟩ = ⟨v, h⟩ then r
        else (q ⟨v, h⟩).1
      have hpr : p r = r := by simp [p]
      have hp_reach : ∀ v : Fin (n + 1), ∃ k : ℕ, p^[k] v = r := by
        intro v
        by_cases hvr : v = r
        · exact ⟨0, hvr⟩
        · obtain ⟨k, hk⟩ := hq ⟨v, hvr⟩
          have hstep : ∀ m (w : {x : Fin (n + 1) // x ≠ r}),
              q (q^[m] w) = q^[m] w → ∃ j, p^[j] w.1 = r := by
            intro m
            induction m with
            | zero =>
              intro w hw
              simp only [Function.iterate_zero_apply] at hw
              exact ⟨1, by simp [p, w.2, hw]⟩
            | succ m ihm =>
              intro w hw
              by_cases hqw : q w = w
              · exact ⟨1, by simp [p, w.2, hqw]⟩
              · have hpw : p w.1 = (q w).1 := by simp [p, w.2, hqw]
                obtain ⟨j, hj⟩ := ihm (q w) (by rwa [Function.iterate_succ_apply] at hw)
                exact ⟨j + 1, by rw [Function.iterate_succ_apply, hpw]; exact hj⟩
          exact hstep k ⟨v, hvr⟩ hk
      refine ⟨p, ?_, ?_⟩
      · simp only [Finset.mem_filter, TSet, Finset.mem_univ, true_and]
        refine ⟨⟨r, hpr, hp_reach⟩, ?_⟩
        have hex : ∃ x, p x = x := ⟨r, hpr⟩
        have hch := Classical.choose_spec hex
        have h1 : r = Classical.choose hex := rootedTreeFn_unique_root hpr hp_reach hch
        simp [rootOf, hex, ← h1]
      · funext ⟨v, hvr⟩
        by_cases hqv : q ⟨v, hvr⟩ = ⟨v, hvr⟩
        · have hpv : p v = r := by simp [p, hvr, hqv]
          simp [hpv, hqv]
        · have hpv : p v = (q ⟨v, hvr⟩).1 := by simp [p, hvr, hqv]
          have hpv_ne : p v ≠ r := by rw [hpv]; exact (q ⟨v, hvr⟩).2
          simp only [dif_neg hpv_ne]
          exact Subtype.ext hpv
  rw [Finset.sum_congr rfl (fun r _ => hfiber r), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

lemma rForest_succ (n : ℕ) :
    rForest (n + 1) = ∑ k ∈ Finset.range (n + 1), n.choose k * rTree (k + 1) * rForest (n - k) := by
  classical
  unfold rForest rTree
  let FSet : Finset (Fin (n + 1) → Fin (n + 1)) := Finset.univ.filter IsRootedForestFn
  have hFSet : (FSet : Set (Fin (n + 1) → Fin (n + 1))) = {p | IsRootedForestFn p} := by
    ext p; simp [FSet]
  rw [← hFSet, Set.ncard_coe_finset]
  -- Component of vertex `0` in `p`: all vertices reaching the same fixed point as `0`
  let fixOf (p : Fin (n + 1) → Fin (n + 1)) (v : Fin (n + 1)) : Fin (n + 1) :=
    if h : ∃ k, p (p^[k] v) = p^[k] v then p^[Nat.find h] v else 0
  have hfix_spec : ∀ {p : Fin (n + 1) → Fin (n + 1)}, IsRootedForestFn p →
      ∀ v, p (fixOf p v) = fixOf p v ∧ ∃ k, p^[k] v = fixOf p v := by
    intro p hp v
    have hv := hp v
    simp only [fixOf, hv, ↓reduceDIte]
    exact ⟨Nat.find_spec hv, Nat.find hv, rfl⟩
  have hfix_step : ∀ {p : Fin (n + 1) → Fin (n + 1)}, IsRootedForestFn p →
      ∀ v, fixOf p (p v) = fixOf p v := by
    intro p hp v
    obtain ⟨hf1, k1, hk1⟩ := hfix_spec hp (p v)
    obtain ⟨hf2, k2, hk2⟩ := hfix_spec hp v
    exact rootedForestFn_unique_fix (k₁ := k1 + 1) (by rw [Function.iterate_succ_apply]; exact hk1) hf1 hk2 hf2
  let comp0 (p : Fin (n + 1) → Fin (n + 1)) : Finset (Fin (n + 1)) :=
    Finset.univ.filter (fun v => fixOf p v = fixOf p 0)
  let S₀ : Finset (Finset (Fin (n + 1))) := Finset.univ.filter (fun S => (0 : Fin (n + 1)) ∈ S)
  rw [Finset.card_eq_sum_card_fiberwise (f := comp0) (t := S₀) (fun p _ => by
    simp [S₀, comp0])]
  -- Group `S ∈ S₀` by `(S.erase 0).card ∈ Finset.range (n + 1)`
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin (n + 1)) => S.card - 1)
    (t := Finset.range (n + 1)) (fun S hS => by
      rw [Finset.mem_range]
      have hle : S.card ≤ n + 1 := by simpa [Fintype.card_fin] using Finset.card_le_univ S
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨0, (Finset.mem_filter.mp hS).2⟩
      omega)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  -- For each `S ∈ S₀` with `S.card - 1 = k`, fiber has size `rTree (k + 1) * rForest (n - k)`
  have hfiber : ∀ S ∈ S₀.filter (fun S => S.card - 1 = k),
      (FSet.filter fun p => comp0 p = S).card =
        Set.ncard {p : Fin (k + 1) → Fin (k + 1) | IsRootedTreeFn p} *
        Set.ncard {p : Fin (n - k) → Fin (n - k) | IsRootedForestFn p} := by
    intro S hS
    simp only [Finset.mem_filter, S₀, Finset.mem_univ, true_and] at hS
    have hScard : S.card = k + 1 := by
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨0, hS.1⟩
      omega
    have hSc_card : (Sᶜ : Finset (Fin (n + 1))).card = n - k := by
      rw [Finset.card_compl, Fintype.card_fin, hScard]; omega
    let eS : {v : Fin (n + 1) // v ∈ S} ≃ Fin (k + 1) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])
    let eSc : {v : Fin (n + 1) // v ∉ S} ≃ Fin (n - k) :=
      Fintype.equivFinOfCardEq (by
        have : Fintype.card {v : Fin (n + 1) // v ∉ S} = (Sᶜ : Finset (Fin (n + 1))).card := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr ⟨fun ⟨v, hv⟩ => ⟨v, Finset.mem_compl.mpr hv⟩,
            fun ⟨v, hv⟩ => ⟨v, Finset.mem_compl.mp hv⟩, fun _ => rfl, fun _ => rfl⟩
        rw [this, hSc_card])
    rw [← ncard_rootedTreeFn_congr eS, ← ncard_rootedForestFn_congr eSc]
    let TS : Finset ({v : Fin (n + 1) // v ∈ S} → {v : Fin (n + 1) // v ∈ S}) :=
      Finset.univ.filter IsRootedTreeFn
    let FSc : Finset ({v : Fin (n + 1) // v ∉ S} → {v : Fin (n + 1) // v ∉ S}) :=
      Finset.univ.filter IsRootedForestFn
    have hTS : (TS : Set ({v : Fin (n + 1) // v ∈ S} → {v : Fin (n + 1) // v ∈ S})) = {p | IsRootedTreeFn p} := by ext p; simp [TS]
    have hFSc : (FSc : Set ({v : Fin (n + 1) // v ∉ S} → {v : Fin (n + 1) // v ∉ S})) = {p | IsRootedForestFn p} := by ext p; simp [FSc]
    rw [← hTS, ← hFSc, Set.ncard_coe_finset, Set.ncard_coe_finset, ← Finset.card_product]
    symm
    apply Finset.card_bij (fun pair _ v =>
      if h : v ∈ S then (pair.1 ⟨v, h⟩).1 else (pair.2 ⟨v, h⟩).1)
    · rintro ⟨p₁, p₂⟩ hpair
      simp only [Finset.mem_product, TS, FSc, Finset.mem_filter, Finset.mem_univ, true_and] at hpair
      obtain ⟨⟨r₁, hr₁, hreach₁⟩, hp₂⟩ := hpair
      let p : Fin (n + 1) → Fin (n + 1) := fun v =>
        if h : v ∈ S then (p₁ ⟨v, h⟩).1 else (p₂ ⟨v, h⟩).1
      have hp_iter_S : ∀ m (v : {x // x ∈ S}), p^[m] v.1 = (p₁^[m] v).1 := by
        intro m
        induction m with
        | zero => intro v; rfl
        | succ m ih => intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp [p, (p₁^[m] v).2]
      have hp_iter_Sc : ∀ m (v : {x // x ∉ S}), p^[m] v.1 = (p₂^[m] v).1 := by
        intro m
        induction m with
        | zero => intro v; rfl
        | succ m ih => intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp [p, (p₂^[m] v).2]
      have hp_for : IsRootedForestFn p := by
        intro v
        by_cases hv : v ∈ S
        · obtain ⟨m, hm⟩ := hreach₁ ⟨v, hv⟩
          refine ⟨m, ?_⟩
          rw [hp_iter_S m ⟨v, hv⟩, hm]; simp [p, r₁.2, hr₁]
        · obtain ⟨m, hm⟩ := hp₂ ⟨v, hv⟩
          refine ⟨m, ?_⟩
          rw [hp_iter_Sc m ⟨v, hv⟩]; simp [p, (p₂^[m] ⟨v, hv⟩).2, hm]
      simp only [Finset.mem_filter, FSet, Finset.mem_univ, true_and]
      refine ⟨hp_for, ?_⟩
      have hfix_S : ∀ (v : {x // x ∈ S}), fixOf p v.1 = r₁.1 := by
        intro v
        obtain ⟨hf, m, hm⟩ := hfix_spec hp_for v.1
        obtain ⟨m₁, hm₁⟩ := hreach₁ v
        exact (rootedForestFn_unique_fix hm hf (k₂ := m₁) (by rw [hp_iter_S, hm₁]) (by simp [p, r₁.2, hr₁]))
      have hfix0 : fixOf p 0 = r₁.1 := hfix_S ⟨0, hS.1⟩
      ext v
      simp only [comp0, Finset.mem_filter, Finset.mem_univ, true_and]
      change fixOf p v = fixOf p 0 ↔ v ∈ S
      rw [hfix0]
      constructor
      · intro hv
        by_contra hnot
        obtain ⟨hf, m, hm⟩ := hfix_spec hp_for v
        rw [hv, hp_iter_Sc m ⟨v, hnot⟩] at hm
        exact (p₂^[m] ⟨v, hnot⟩).2 (hm.symm ▸ r₁.2)
      · intro hv; exact hfix_S ⟨v, hv⟩
    · rintro ⟨p₁, p₂⟩ _ ⟨q₁, q₂⟩ _ heq
      apply Prod.ext
      · funext v
        have h := congrFun heq v.1
        simp only [v.2, ↓reduceDIte] at h
        exact Subtype.ext h
      · funext v
        have h := congrFun heq v.1
        simp only [v.2, ↓reduceDIte] at h
        exact Subtype.ext h
    · intro p hp
      simp only [Finset.mem_filter, FSet, Finset.mem_univ, true_and] at hp
      obtain ⟨hp_for, hcomp⟩ := hp
      have hmemS : ∀ v, v ∈ S ↔ fixOf p v = fixOf p 0 := fun v => by
        rw [← hcomp]; simp [comp0]
      have hp_S : ∀ v ∈ S, p v ∈ S := fun v hv => by
        rw [hmemS] at hv ⊢; rwa [hfix_step hp_for v]
      have hp_Sc : ∀ v ∉ S, p v ∉ S := fun v hv hmem => by
        rw [hmemS] at hv hmem; rw [hfix_step hp_for v] at hmem; exact hv hmem
      let p₁ : {v : Fin (n + 1) // v ∈ S} → {v : Fin (n + 1) // v ∈ S} :=
        fun v => ⟨p v.1, hp_S v.1 v.2⟩
      let p₂ : {v : Fin (n + 1) // v ∉ S} → {v : Fin (n + 1) // v ∉ S} :=
        fun v => ⟨p v.1, hp_Sc v.1 v.2⟩
      have hp1_iter : ∀ m (v : {x // x ∈ S}), (p₁^[m] v).1 = p^[m] v.1 := by
        intro m; induction m with
        | zero => intro v; rfl
        | succ m ih => intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact congrArg p (ih v)
      have hp2_iter : ∀ m (v : {x // x ∉ S}), (p₂^[m] v).1 = p^[m] v.1 := by
        intro m; induction m with
        | zero => intro v; rfl
        | succ m ih => intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact congrArg p (ih v)
      refine ⟨(p₁, p₂), ?_, ?_⟩
      · simp only [Finset.mem_product, TS, FSc, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨⟨fixOf p 0, (hmemS _).mpr (by
            obtain ⟨hf, m, hm⟩ := hfix_spec hp_for 0
            obtain ⟨hf', m', hm'⟩ := hfix_spec hp_for (fixOf p 0)
            exact rootedForestFn_unique_fix hm' hf' (k₂ := 0) rfl hf)⟩, ?_, fun v => ?_⟩, fun v => ?_⟩
        · apply Subtype.ext; exact (hfix_spec hp_for 0).1
        · obtain ⟨_, m, hm⟩ := hfix_spec hp_for v.1
          exact ⟨m, Subtype.ext (by rw [hp1_iter, hm, (hmemS v.1).mp v.2])⟩
        · obtain ⟨hf, m, hm⟩ := hfix_spec hp_for v.1
          exact ⟨m, Subtype.ext (by change p (p₂^[m] v).1 = (p₂^[m] v).1; rw [hp2_iter, hm, hf])⟩
      · ext v
        by_cases hv : v ∈ S <;> simp [hv, p₁, p₂]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  -- Count `S₀.filter (fun S => S.card - 1 = k)` = `n.choose k`
  have hcount : (S₀.filter fun S => S.card - 1 = k).card = n.choose k := by
    trans ((Finset.univ.erase (0 : Fin (n + 1))).powersetCard k).card
    · apply Finset.card_bij (fun S _ => S.erase 0)
      · intro S hS
        simp only [Finset.mem_filter, S₀, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hS ⊢
        refine ⟨fun v hv => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1, Finset.mem_univ v⟩, ?_⟩
        rw [Finset.card_erase_of_mem hS.1, hS.2]
      · intro S₁ hS₁ S₂ hS₂ heq
        simp only [Finset.mem_filter, S₀, Finset.mem_univ, true_and] at hS₁ hS₂
        rw [← Finset.insert_erase hS₁.1, ← Finset.insert_erase hS₂.1, heq]
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        have h0T : (0 : Fin (n + 1)) ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
        refine ⟨insert 0 T, ?_, Finset.erase_insert h0T⟩
        simp only [Finset.mem_filter, S₀, Finset.mem_univ, true_and]
        exact ⟨Finset.mem_insert_self _ _, by rw [Finset.card_insert_of_notMem h0T, hT.2]; omega⟩
    · rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]; simp
  rw [hcount, mul_assoc]

open PowerSeries in
lemma egf_rTree_eq_T {T : PowerSeries ℚ}
    (hT0 : constantCoeff T = 0) (hT : T = X * PowerSeries.subst T (exp ℚ)) :
    egf rTree = T := by
  have hRT0 : constantCoeff (egf rTree) = 0 := by
    rw [constantCoeff_egf, rTree_zero, Nat.cast_zero]
  have hRF0 : constantCoeff (egf rForest) = 1 := by
    rw [constantCoeff_egf, rForest_zero, Nat.cast_one]
  have hRF_ode : d⁄dX ℚ (egf rForest) = d⁄dX ℚ (egf rTree) * egf rForest :=
    egf_ode_of_rec rForest_succ
  have hexp_ode := subst_exp_ode hRT0
  have hRF_eq : egf rForest = PowerSeries.subst (egf rTree) (exp ℚ) :=
    ode_unique hRF_ode hexp_ode.2 (hRF0.trans hexp_ode.1.symm)
  have hRT_eq : egf rTree = X * PowerSeries.subst (egf rTree) (exp ℚ) := by
    rw [← hRF_eq]
    ext n
    cases n with
    | zero =>
      rw [coeff_egf, rTree_zero, coeff_zero_X_mul]; simp
    | succ m =>
      rw [coeff_egf, coeff_succ_X_mul, coeff_egf, rTree_succ m, Nat.factorial_succ]
      push_cast
      have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
      have hfm : (Nat.factorial m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp
  exact egf_unique_tree hRT0 hRT_eq hT0 hT

/-- Number of ordered sequences of rooted labeled trees partitioning `Fin n`. -/
noncomputable def seqRT : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ k ∈ Finset.range (n + 1), (n + 1).choose (k + 1) * rTree (k + 1) * seqRT (n - k)

/-- Number of ordered sequences of at least 2 rooted labeled trees partitioning `Fin n`. -/
noncomputable def seqRT2 (n : ℕ) : ℕ :=
  seqRT n - (if n = 0 then 1 else 0) - rTree n

lemma seqRT_ge_rTree (n : ℕ) : (if n = 0 then 1 else 0) + rTree n ≤ seqRT n := by
  cases n with
  | zero => simp [seqRT, rTree_zero]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, seqRT]
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
    have hle := Finset.single_le_sum (f := fun k => (m + 1).choose (k + 1) * rTree (k + 1) * seqRT (m - k))
      (fun _ _ => Nat.zero_le _) hmem
    simpa [seqRT] using hle

open PowerSeries in
lemma one_sub_T_mul_egf_seqRT : (1 - egf rTree) * egf seqRT = 1 := by
  have hmul : egf seqRT = 1 + egf rTree * egf seqRT := by
    ext n
    cases n with
    | zero =>
      rw [coeff_egf, map_add, coeff_zero_eq_constantCoeff, map_one, map_mul,
        constantCoeff_egf, rTree_zero]
      simp [seqRT]
    | succ m =>
      rw [coeff_egf, map_add, coeff_one, if_neg (Nat.succ_ne_zero m), zero_add,
        coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
      simp only [coeff_egf, rTree_zero, Nat.cast_zero, zero_div, zero_mul, add_zero]
      simp only [seqRT, Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      have hsub : m + 1 - (k + 1) = m - k := Nat.succ_sub_succ_eq_sub m k
      rw [hsub]
      have hch : ((m + 1).choose (k + 1) : ℚ) * (Nat.factorial (k + 1) : ℚ) *
          (Nat.factorial (m - k) : ℚ) = (Nat.factorial (m + 1) : ℚ) := by
        rw [← hsub]
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ (Nat.le_of_lt_succ hk))
      have hfm1 : (Nat.factorial (m + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfk1 : (Nat.factorial (k + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfmk : (Nat.factorial (m - k) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      field_simp
      linear_combination (rTree (k + 1) : ℚ) * (seqRT (m - k) : ℚ) * hch
  linear_combination hmul

open PowerSeries in
lemma egf_seqRT2_eq : egf seqRT2 = egf seqRT - 1 - egf rTree := by
  ext n
  rw [coeff_egf, map_sub, map_sub, coeff_egf, coeff_egf, coeff_one]
  have hle := seqRT_ge_rTree n
  have hsub : (seqRT2 n : ℚ) = (seqRT n : ℚ) - (if n = 0 then (1 : ℚ) else 0) - (rTree n : ℚ) := by
    unfold seqRT2
    have h1 : (if n = 0 then 1 else 0) ≤ seqRT n := le_trans (Nat.le_add_right _ _) hle
    have h2 : rTree n ≤ seqRT n - (if n = 0 then 1 else 0) := by omega
    rw [Nat.cast_sub h2, Nat.cast_sub h1]
    split_ifs <;> simp
  rw [hsub]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero]
    ring

/-! ### Part 2.3: Choosable loop-graphs, connected components, and unicyclic decomposition -/

/-- A function `f : V → V` with no 2-cycles (`u ≠ v → ¬ (f u = v ∧ f v = u)`). -/
def IsNo2CycFn {V : Type*} (f : V → V) : Prop :=
  ∀ u v : V, u ≠ v → ¬ (f u = v ∧ f v = u)

/-- The loop-graph `{s(v, f v) | v ∈ V}` generated by a function `f : V → V`. -/
def graphOfFn {V : Type*} [Fintype V] [DecidableEq V] (f : V → V) : Finset (Sym2 V) :=
  Finset.univ.image (fun v => s(v, f v))

lemma graphOfFn_inj {V : Type*} [Fintype V] [DecidableEq V] {f : V → V} (hf : IsNo2CycFn f) :
    Function.Injective (fun v : V => s(v, f v)) := by
  intro u v heq
  by_contra huv
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
  rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact huv h1
  · exact hf u v huv ⟨h2, h1.symm⟩

lemma card_graphOfFn {V : Type*} [Fintype V] [DecidableEq V] {f : V → V} (hf : IsNo2CycFn f) :
    (graphOfFn f).card = Fintype.card V := by
  unfold graphOfFn
  rw [Finset.card_image_of_injective _ (graphOfFn_inj hf), Finset.card_univ]

lemma choosable_iff_exists_no2CycFn {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (Sym2 V)) :
    (E.card = Fintype.card V ∧
      ∃ c : Sym2 V → V, (∀ e ∈ E, c e ∈ e) ∧ Set.InjOn c (E : Set (Sym2 V))) ↔
    ∃ f : V → V, IsNo2CycFn f ∧ E = graphOfFn f := by
  classical
  constructor
  · rintro ⟨hcard, c, hce, hinj⟩
    have hsurj : E.image c = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_image_of_injOn hinj, hcard, Finset.card_univ]
    have hex : ∀ v : V, ∃ e ∈ E, c e = v := fun v =>
      Finset.mem_image.mp (hsurj ▸ Finset.mem_univ v)
    choose eOf heOf hceOf using hex
    have hv_mem : ∀ v : V, v ∈ eOf v := fun v => by
      have h1 := hce (eOf v) (heOf v); rwa [hceOf v] at h1
    have hex_other : ∀ v : V, ∃ w : V, eOf v = s(v, w) := fun v =>
      Sym2.mem_iff_exists.mp (hv_mem v)
    choose f hf using hex_other
    refine ⟨f, fun u v huv ⟨h1, h2⟩ => ?_, ?_⟩
    · have he_eq : eOf u = eOf v := by rw [hf u, hf v, h1, h2, Sym2.eq_swap]
      have : u = v := by rw [← hceOf u, ← hceOf v, he_eq]
      exact huv this
    · ext e
      simp only [graphOfFn, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro he
        refine ⟨c e, ?_⟩
        rw [← hf (c e)]
        exact hinj (heOf (c e)) he (hceOf (c e))
      · rintro ⟨v, rfl⟩
        rw [← hf v]
        exact heOf v
  · rintro ⟨f, hf, rfl⟩
    refine ⟨card_graphOfFn hf, fun e =>
      if h : ∃ v : V, s(v, f v) = e then Classical.choose h else e.out.1,
      fun e he => ?_, fun e₁ he₁ e₂ he₂ heq => ?_⟩
    · simp only [graphOfFn, Finset.mem_image, Finset.mem_univ, true_and] at he
      dsimp only
      rw [dif_pos he]
      let v := Classical.choose he
      have hv : s(v, f v) = e := Classical.choose_spec he
      change v ∈ e
      rw [← hv]
      exact Sym2.mem_mk_left _ _
    · simp only [Finset.mem_coe, graphOfFn, Finset.mem_image, Finset.mem_univ, true_and] at he₁ he₂
      dsimp only at heq
      rw [dif_pos he₁, dif_pos he₂] at heq
      rw [← Classical.choose_spec he₁, ← Classical.choose_spec he₂, heq]

/-- Reachability in a loop-graph `E`. -/
def loopReach {V : Type*} (E : Finset (Sym2 V)) : V → V → Prop :=
  Relation.EqvGen (fun a b => s(a, b) ∈ E)

/-- A loop-graph is connected if `V` is nonempty and all pairs of vertices are `loopReach`. -/
def IsConnLoopGraph {V : Type*} (E : Finset (Sym2 V)) : Prop :=
  Nonempty V ∧ ∀ u v : V, loopReach E u v

/-- A connected choosable loop-graph on `V` with `|V|` edges. -/
def IsConnChoosable {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (Sym2 V)) : Prop :=
  IsConnLoopGraph E ∧ ∃ f : V → V, IsNo2CycFn f ∧ E = graphOfFn f

/-- Number of connected choosable loop-graphs on `Fin n` with `n` edges. -/
noncomputable def connChoosable (n : ℕ) : ℕ :=
  Set.ncard {E : Finset (Sym2 (Fin n)) | IsConnChoosable E}

lemma choosable_zero : choosable 0 = 1 := by
  unfold choosable
  have heq : {E : Finset (Sym2 (Fin 0)) | E.card = 0 ∧
      ∃ c : Sym2 (Fin 0) → Fin 0, (∀ e ∈ E, c e ∈ e) ∧ Set.InjOn c (E : Set (Sym2 (Fin 0)))} = {∅} := by
    ext E
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h0, _⟩; exact Finset.card_eq_zero.mp h0
    · rintro rfl
      exact ⟨rfl, fun e => e.out.1, fun e he => (Finset.notMem_empty e he).elim,
        fun e he => (Finset.notMem_empty e he).elim⟩
  rw [heq, Set.ncard_singleton]

lemma connChoosable_zero : connChoosable 0 = 0 := by
  unfold connChoosable
  have : {E : Finset (Sym2 (Fin 0)) | IsConnChoosable E} = ∅ := by
    ext E; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨⟨v⟩, _⟩, _⟩; exact v.elim0
  rw [this, Set.ncard_empty]

lemma ncard_choosable_congr {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : V ≃ W) :
    Set.ncard {E : Finset (Sym2 V) | ∃ f : V → V, IsNo2CycFn f ∧ E = graphOfFn f} =
    Set.ncard {E : Finset (Sym2 W) | ∃ f : W → W, IsNo2CycFn f ∧ E = graphOfFn f} := by
  let emb : Sym2 V ↪ Sym2 W := ⟨Sym2.map e, Sym2.map.injective e.injective⟩
  apply Set.ncard_congr (fun E _ => E.map emb)
  · rintro E ⟨f, hf, rfl⟩
    refine ⟨e ∘ f ∘ e.symm, fun u v huv ⟨h1, h2⟩ => ?_, ?_⟩
    · exact hf (e.symm u) (e.symm v) (fun h => huv (e.symm.injective h))
        ⟨e.injective (by simpa using h1), e.injective (by simpa using h2)⟩
    · ext p
      simp only [Finset.mem_map, graphOfFn, Finset.mem_image, Finset.mem_univ, true_and,
        emb, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
        exact ⟨e v, by simp⟩
      · rintro ⟨w, rfl⟩
        exact ⟨s(e.symm w, f (e.symm w)), ⟨e.symm w, rfl⟩, by simp⟩
  · intro E₁ _ E₂ _ heq; exact Finset.map_injective emb heq
  · rintro _ ⟨g, hg, rfl⟩
    let emb' : Sym2 W ↪ Sym2 V := ⟨Sym2.map e.symm, Sym2.map.injective e.symm.injective⟩
    refine ⟨(graphOfFn g).map emb', ⟨e.symm ∘ g ∘ e, fun u v huv ⟨h1, h2⟩ => ?_, ?_⟩, ?_⟩
    · exact hg (e u) (e v) (fun h => huv (e.injective h))
        ⟨e.symm.injective (by simpa using h1), e.symm.injective (by simpa using h2)⟩
    · ext p
      simp only [Finset.mem_map, graphOfFn, Finset.mem_image, Finset.mem_univ, true_and,
        emb', Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
        exact ⟨e.symm w, by simp⟩
      · rintro ⟨v, rfl⟩
        exact ⟨s(e v, g (e v)), ⟨e v, rfl⟩, by simp⟩
    · ext p
      simp only [Finset.mem_map, emb, emb', Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; simpa [Sym2.map_map] using hq
      · intro hp; exact ⟨Sym2.map e.symm p, ⟨p, hp, rfl⟩, by simp [Sym2.map_map]⟩

lemma ncard_connChoosable_congr {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : V ≃ W) :
    Set.ncard {E : Finset (Sym2 V) | IsConnChoosable E} =
    Set.ncard {E : Finset (Sym2 W) | IsConnChoosable E} := by
  let emb : Sym2 V ↪ Sym2 W := ⟨Sym2.map e, Sym2.map.injective e.injective⟩
  have hreach_map : ∀ (E : Finset (Sym2 V)) (u v : V),
      loopReach E u v → loopReach (E.map emb) (e u) (e v) := by
    intro E u v h
    induction h with
    | rel a b hab =>
      exact Relation.EqvGen.rel _ _ (Finset.mem_map.mpr ⟨s(a, b), hab, by simp [emb]⟩)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hreach_unmap : ∀ (E : Finset (Sym2 V)) (u v : W),
      loopReach (E.map emb) u v → loopReach E (e.symm u) (e.symm v) := by
    intro E u v h
    induction h with
    | rel a b hab =>
      obtain ⟨p, hp, hpe⟩ := Finset.mem_map.mp hab
      have hpe' : p = s(e.symm a, e.symm b) := by
        have := congrArg (Sym2.map e.symm) hpe
        simpa [emb, Sym2.map_map] using this
      exact Relation.EqvGen.rel _ _ (hpe' ▸ hp)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  apply Set.ncard_congr (fun E _ => E.map emb)
  · rintro E ⟨⟨⟨v₀⟩, hconn⟩, f, hf, rfl⟩
    refine ⟨⟨⟨e v₀⟩, fun u v => ?_⟩, e ∘ f ∘ e.symm, fun u v huv ⟨h1, h2⟩ => ?_, ?_⟩
    · have h := hreach_map (graphOfFn f) (e.symm u) (e.symm v) (hconn _ _)
      simpa using h
    · exact hf (e.symm u) (e.symm v) (fun h => huv (e.symm.injective h))
        ⟨e.injective (by simpa using h1), e.injective (by simpa using h2)⟩
    · ext p
      simp only [Finset.mem_map, graphOfFn, Finset.mem_image, Finset.mem_univ, true_and,
        emb, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨e v, by simp⟩
      · rintro ⟨w, rfl⟩; exact ⟨s(e.symm w, f (e.symm w)), ⟨e.symm w, rfl⟩, by simp⟩
  · intro E₁ _ E₂ _ heq; exact Finset.map_injective emb heq
  · rintro _ ⟨⟨⟨w₀⟩, hconn⟩, g, hg, rfl⟩
    let emb' : Sym2 W ↪ Sym2 V := ⟨Sym2.map e.symm, Sym2.map.injective e.symm.injective⟩
    have hmap_back : ((graphOfFn g).map emb').map emb = graphOfFn g := by
      ext p
      simp only [Finset.mem_map, emb, emb', Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; simpa [Sym2.map_map] using hq
      · intro hp; exact ⟨Sym2.map e.symm p, ⟨p, hp, rfl⟩, by simp [Sym2.map_map]⟩
    refine ⟨(graphOfFn g).map emb', ⟨⟨⟨e.symm w₀⟩, fun u v => ?_⟩, e.symm ∘ g ∘ e, fun u v huv ⟨h1, h2⟩ => ?_, ?_⟩,
      hmap_back⟩
    · have h := hreach_unmap ((graphOfFn g).map emb') (e u) (e v) (by rw [hmap_back]; exact hconn (e u) (e v))
      simpa using h
    · exact hg (e u) (e v) (fun h => huv (e.injective h))
        ⟨e.symm.injective (by simpa using h1), e.symm.injective (by simpa using h2)⟩
    · ext p
      simp only [Finset.mem_map, graphOfFn, Finset.mem_image, Finset.mem_univ, true_and,
        emb', Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨e.symm w, by simp⟩
      · rintro ⟨v, rfl⟩; exact ⟨s(e v, g (e v)), ⟨e v, rfl⟩, by simp⟩

lemma choosable_succ (n : ℕ) :
    choosable (n + 1) =
      ∑ k ∈ Finset.range (n + 1), n.choose k * connChoosable (k + 1) * choosable (n - k) := by
  classical
  have hchoos_eq : ∀ m, choosable m =
      Set.ncard {E : Finset (Sym2 (Fin m)) | ∃ f : Fin m → Fin m, IsNo2CycFn f ∧ E = graphOfFn f} := by
    intro m; unfold choosable; congr 1; ext E
    simpa [Fintype.card_fin] using choosable_iff_exists_no2CycFn E
  rw [hchoos_eq (n + 1)]
  let CAll : Finset (Finset (Sym2 (Fin (n + 1)))) :=
    Finset.univ.filter (fun E => ∃ f : Fin (n + 1) → Fin (n + 1), IsNo2CycFn f ∧ E = graphOfFn f)
  have hCAll : (CAll : Set (Finset (Sym2 (Fin (n + 1))))) =
      {E | ∃ f : Fin (n + 1) → Fin (n + 1), IsNo2CycFn f ∧ E = graphOfFn f} := by
    ext E; simp [CAll]
  rw [← hCAll, Set.ncard_coe_finset]
  let comp0 (E : Finset (Sym2 (Fin (n + 1)))) : Finset (Fin (n + 1)) :=
    Finset.univ.filter (fun v => loopReach E 0 v)
  let S₀ : Finset (Finset (Fin (n + 1))) := Finset.univ.filter (fun S => (0 : Fin (n + 1)) ∈ S)
  rw [Finset.card_eq_sum_card_fiberwise (f := comp0) (t := S₀) (fun E _ => by
    simp only [S₀, comp0, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; exact Relation.EqvGen.refl 0)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin (n + 1)) => S.card - 1)
    (t := Finset.range (n + 1)) (fun S hS => by
      rw [Finset.mem_range]
      have hle : S.card ≤ n + 1 := by simpa [Fintype.card_fin] using Finset.card_le_univ S
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨0, (Finset.mem_filter.mp hS).2⟩
      omega)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have hfiber : ∀ S ∈ S₀.filter (fun S => S.card - 1 = k),
      (CAll.filter fun E => comp0 E = S).card = connChoosable (k + 1) * choosable (n - k) := by
    intro S hS
    simp only [Finset.mem_filter, S₀, Finset.mem_univ, true_and] at hS
    have hScard : S.card = k + 1 := by
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨0, hS.1⟩
      omega
    have hSc_card : (Sᶜ : Finset (Fin (n + 1))).card = n - k := by
      rw [Finset.card_compl, Fintype.card_fin, hScard]; omega
    let eS : {v : Fin (n + 1) // v ∈ S} ≃ Fin (k + 1) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])
    let eSc : {v : Fin (n + 1) // v ∉ S} ≃ Fin (n - k) :=
      Fintype.equivFinOfCardEq (by
        have : Fintype.card {v : Fin (n + 1) // v ∉ S} = (Sᶜ : Finset (Fin (n + 1))).card := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr ⟨fun ⟨v, hv⟩ => ⟨v, Finset.mem_compl.mpr hv⟩,
            fun ⟨v, hv⟩ => ⟨v, Finset.mem_compl.mp hv⟩, fun _ => rfl, fun _ => rfl⟩
        rw [this, hSc_card])
    unfold connChoosable
    rw [hchoos_eq (n - k), ← ncard_connChoosable_congr eS, ← ncard_choosable_congr eSc]
    let CS : Finset (Finset (Sym2 {v : Fin (n + 1) // v ∈ S})) :=
      Finset.univ.filter IsConnChoosable
    let CSc : Finset (Finset (Sym2 {v : Fin (n + 1) // v ∉ S})) :=
      Finset.univ.filter (fun E => ∃ f, IsNo2CycFn f ∧ E = graphOfFn f)
    have hCS : (CS : Set (Finset (Sym2 {v : Fin (n + 1) // v ∈ S}))) = {E | IsConnChoosable E} := by ext E; simp [CS]
    have hCSc : (CSc : Set (Finset (Sym2 {v : Fin (n + 1) // v ∉ S}))) = {E | ∃ f, IsNo2CycFn f ∧ E = graphOfFn f} := by ext E; simp [CSc]
    rw [← hCS, ← hCSc, Set.ncard_coe_finset, Set.ncard_coe_finset, ← Finset.card_product]
    let embS : Sym2 {v : Fin (n + 1) // v ∈ S} ↪ Sym2 (Fin (n + 1)) :=
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
    let embSc : Sym2 {v : Fin (n + 1) // v ∉ S} ↪ Sym2 (Fin (n + 1)) :=
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
    symm
    apply Finset.card_bij (fun pair _ => pair.1.map embS ∪ pair.2.map embSc)
    · rintro ⟨E₁, E₂⟩ hpair
      simp only [Finset.mem_product, CS, CSc, Finset.mem_filter, Finset.mem_univ, true_and,
        IsConnChoosable] at hpair
      obtain ⟨⟨⟨_, hconn₁⟩, f₁, hf₁, rfl⟩, f₂, hf₂, rfl⟩ := hpair
      let f : Fin (n + 1) → Fin (n + 1) := fun v =>
        if h : v ∈ S then (f₁ ⟨v, h⟩).1 else (f₂ ⟨v, h⟩).1
      have hE_eq : (graphOfFn f₁).map embS ∪ (graphOfFn f₂).map embSc = graphOfFn f := by
        ext e
        simp only [Finset.mem_union, Finset.mem_map, graphOfFn, Finset.mem_image, Finset.mem_univ,
          true_and, embS, embSc, Function.Embedding.coeFn_mk]
        constructor
        · rintro (⟨_, ⟨v, rfl⟩, rfl⟩ | ⟨_, ⟨v, rfl⟩, rfl⟩)
          · exact ⟨v.1, by simp [f, v.2]⟩
          · exact ⟨v.1, by simp [f, v.2]⟩
        · rintro ⟨v, rfl⟩
          by_cases hv : v ∈ S
          · left; exact ⟨s(⟨v, hv⟩, f₁ ⟨v, hv⟩), ⟨⟨v, hv⟩, rfl⟩, by simp [f, hv]⟩
          · right; exact ⟨s(⟨v, hv⟩, f₂ ⟨v, hv⟩), ⟨⟨v, hv⟩, rfl⟩, by simp [f, hv]⟩
      have hf : IsNo2CycFn f := by
        intro u v huv ⟨h1, h2⟩
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · exact hf₁ ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h))
            ⟨Subtype.ext (by simpa [f, hu] using h1), Subtype.ext (by simpa [f, hv] using h2)⟩
        · have : v ∈ S := by rw [← h1]; simp [f, hu]
          exact hv this
        · have : u ∈ S := by rw [← h2]; simp [f, hv]
          exact hu this
        · exact hf₂ ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h))
            ⟨Subtype.ext (by simpa [f, hu] using h1), Subtype.ext (by simpa [f, hv] using h2)⟩
      simp only [Finset.mem_filter, CAll, Finset.mem_univ, true_and]
      refine ⟨⟨f, hf, hE_eq⟩, ?_⟩
      ext v
      simp only [comp0, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hreach
        have hpres : ∀ a b, loopReach ((graphOfFn f₁).map embS ∪ (graphOfFn f₂).map embSc) a b →
            (a ∈ S ↔ b ∈ S) := by
          intro a b hr
          induction hr with
          | rel x y hxy =>
            rcases Finset.mem_union.mp hxy with h1 | h2
            · obtain ⟨p, _, hp⟩ := Finset.mem_map.mp h1
              induction p using Sym2.ind with
              | _ p1 p2 =>
                simp only [embS, Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.eq, Sym2.rel_iff',
                  Prod.mk.injEq, Prod.swap_prod_mk] at hp
                rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [p1.2, p2.2]
            · obtain ⟨p, _, hp⟩ := Finset.mem_map.mp h2
              induction p using Sym2.ind with
              | _ p1 p2 =>
                simp only [embSc, Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.eq, Sym2.rel_iff',
                  Prod.mk.injEq, Prod.swap_prod_mk] at hp
                rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [p1.2, p2.2]
          | refl _ => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        exact (hpres 0 v hreach).mp hS.1
      · intro hv
        have hlift : ∀ a b : {x // x ∈ S}, loopReach (graphOfFn f₁) a b →
            loopReach ((graphOfFn f₁).map embS ∪ (graphOfFn f₂).map embSc) a.1 b.1 := by
          intro a b hr
          induction hr with
          | rel x y hxy =>
            exact Relation.EqvGen.rel _ _ (Finset.mem_union_left _
              (Finset.mem_map.mpr ⟨s(x, y), hxy, rfl⟩))
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        exact hlift ⟨0, hS.1⟩ ⟨v, hv⟩ (hconn₁ ⟨0, hS.1⟩ ⟨v, hv⟩)
    · rintro ⟨E₁, E₂⟩ _ ⟨F₁, F₂⟩ _ heq
      have hdisj : ∀ (A : Finset (Sym2 {v // v ∈ S})) (B : Finset (Sym2 {v // v ∉ S})) (e : Sym2 (Fin (n + 1))),
          e ∈ A.map embS → e ∉ B.map embSc := by
        intro A B e hA hB
        obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hA
        obtain ⟨q, _, hq⟩ := Finset.mem_map.mp hB
        induction p using Sym2.ind with
        | _ p1 p2 =>
          induction q using Sym2.ind with
          | _ q1 q2 =>
            simp only [embS, embSc, Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.eq, Sym2.rel_iff',
              Prod.mk.injEq, Prod.swap_prod_mk] at hq
            rcases hq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact q1.2 (h1 ▸ p1.2)
            · exact q1.2 (h1 ▸ p2.2)
      have h1 : E₁ = F₁ := by
        apply Finset.map_injective embS
        ext e
        constructor
        · intro he
          have : e ∈ F₁.map embS ∪ F₂.map embSc := heq ▸ Finset.mem_union_left _ he
          exact (Finset.mem_union.mp this).resolve_right (hdisj E₁ F₂ e he)
        · intro he
          have : e ∈ E₁.map embS ∪ E₂.map embSc := heq.symm ▸ Finset.mem_union_left _ he
          exact (Finset.mem_union.mp this).resolve_right (hdisj F₁ E₂ e he)
      have h2 : E₂ = F₂ := by
        apply Finset.map_injective embSc
        ext e
        constructor
        · intro he
          have : e ∈ F₁.map embS ∪ F₂.map embSc := heq ▸ Finset.mem_union_right _ he
          exact (Finset.mem_union.mp this).resolve_left (fun h => hdisj F₁ E₂ e h he)
        · intro he
          have : e ∈ E₁.map embS ∪ E₂.map embSc := heq.symm ▸ Finset.mem_union_right _ he
          exact (Finset.mem_union.mp this).resolve_left (fun h => hdisj E₁ F₂ e h he)
      exact Prod.ext h1 h2
    · intro E hE
      simp only [Finset.mem_filter, CAll, Finset.mem_univ, true_and] at hE
      obtain ⟨⟨f, hf, rfl⟩, hcomp⟩ := hE
      have hmemS : ∀ v, v ∈ S ↔ loopReach (graphOfFn f) 0 v := fun v => by
        rw [← hcomp]; simp [comp0]
      have hf_S : ∀ v ∈ S, f v ∈ S := fun v hv => by
        rw [hmemS] at hv ⊢
        exact Relation.EqvGen.trans _ _ _ hv
          (Relation.EqvGen.rel _ _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩))
      have hf_Sc : ∀ v ∉ S, f v ∉ S := fun v hv hmem => by
        rw [hmemS] at hv hmem
        exact hv (Relation.EqvGen.trans _ _ _ hmem
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
            (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩))))
      let f₁ : {v : Fin (n + 1) // v ∈ S} → {v : Fin (n + 1) // v ∈ S} :=
        fun v => ⟨f v.1, hf_S v.1 v.2⟩
      let f₂ : {v : Fin (n + 1) // v ∉ S} → {v : Fin (n + 1) // v ∉ S} :=
        fun v => ⟨f v.1, hf_Sc v.1 v.2⟩
      have hE_split : (graphOfFn f₁).map embS ∪ (graphOfFn f₂).map embSc = graphOfFn f := by
        ext e
        simp only [Finset.mem_union, Finset.mem_map, graphOfFn, Finset.mem_image, Finset.mem_univ,
          true_and, embS, embSc, Function.Embedding.coeFn_mk]
        constructor
        · rintro (⟨_, ⟨v, rfl⟩, rfl⟩ | ⟨_, ⟨v, rfl⟩, rfl⟩)
          · exact ⟨v.1, rfl⟩
          · exact ⟨v.1, rfl⟩
        · rintro ⟨v, rfl⟩
          by_cases hv : v ∈ S
          · left; exact ⟨s(⟨v, hv⟩, f₁ ⟨v, hv⟩), ⟨⟨v, hv⟩, rfl⟩, rfl⟩
          · right; exact ⟨s(⟨v, hv⟩, f₂ ⟨v, hv⟩), ⟨⟨v, hv⟩, rfl⟩, rfl⟩
      refine ⟨(graphOfFn f₁, graphOfFn f₂), ?_, hE_split⟩
      simp only [Finset.mem_product, CS, CSc, Finset.mem_filter, Finset.mem_univ, true_and,
        IsConnChoosable]
      refine ⟨⟨⟨⟨⟨0, hS.1⟩⟩, fun u v => ?_⟩, f₁, fun u v huv ⟨h1, h2⟩ =>
          hf u.1 v.1 (fun h => huv (Subtype.ext h)) ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩,
          rfl⟩,
        f₂, fun u v huv ⟨h1, h2⟩ =>
          hf u.1 v.1 (fun h => huv (Subtype.ext h)) ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩,
          rfl⟩
      -- Connectedness of `graphOfFn f₁`: any `loopReach (graphOfFn f) u.1 v.1` stays inside `S`!
      have hreach_uv : loopReach (graphOfFn f) u.1 v.1 :=
        Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ ((hmemS u.1).mp u.2)) ((hmemS v.1).mp v.2)
      have hdown : ∀ a b : Fin (n + 1), loopReach (graphOfFn f) a b →
          ∀ (ha : a ∈ S) (hb : b ∈ S), loopReach (graphOfFn f₁) ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b hr
        induction hr with
        | rel x y hxy =>
          intro hx hy
          apply Relation.EqvGen.rel
          obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hxy
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hw
          rcases hw with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
          · exact Finset.mem_image.mpr ⟨⟨w, hx⟩, Finset.mem_univ _, rfl⟩
          · subst h1; subst h2
            rw [Sym2.eq_swap]
            exact Finset.mem_image.mpr ⟨⟨w, hy⟩, Finset.mem_univ _, rfl⟩
        | refl _ => intro ha hb; exact Relation.EqvGen.refl _
        | symm _ _ _ ih => intro ha hb; exact Relation.EqvGen.symm _ _ (ih hb ha)
        | trans a b c hab _ ih1 ih2 =>
          intro ha hc
          have hb : b ∈ S := (hmemS b).mpr (Relation.EqvGen.trans _ _ _ ((hmemS a).mp ha) hab)
          exact Relation.EqvGen.trans _ _ _ (ih1 ha hb) (ih2 hb hc)
      exact hdown u.1 v.1 hreach_uv u.2 v.2
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  have hcount : (S₀.filter fun S => S.card - 1 = k).card = n.choose k := by
    trans ((Finset.univ.erase (0 : Fin (n + 1))).powersetCard k).card
    · apply Finset.card_bij (fun S _ => S.erase 0)
      · intro S hS
        simp only [Finset.mem_filter, S₀, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hS ⊢
        refine ⟨fun v hv => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1, Finset.mem_univ v⟩, ?_⟩
        rw [Finset.card_erase_of_mem hS.1, hS.2]
      · intro S₁ hS₁ S₂ hS₂ heq
        simp only [Finset.mem_filter, S₀, Finset.mem_univ, true_and] at hS₁ hS₂
        rw [← Finset.insert_erase hS₁.1, ← Finset.insert_erase hS₂.1, heq]
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        have h0T : (0 : Fin (n + 1)) ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
        refine ⟨insert 0 T, ?_, Finset.erase_insert h0T⟩
        simp only [Finset.mem_filter, S₀, Finset.mem_univ, true_and]
        exact ⟨Finset.mem_insert_self _ _, by rw [Finset.card_insert_of_notMem h0T, hT.2]; omega⟩
    · rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]; simp
  rw [hcount, mul_assoc]

/-! ### Part 2.4: Looped vs loop-free connected choosable loop-graphs -/

/-- A loop-graph has a loop if it contains some diagonal edge `s(v, v)`. -/
def HasLoop {V : Type*} (E : Finset (Sym2 V)) : Prop :=
  ∃ v : V, s(v, v) ∈ E

/-- Number of loop-free connected choosable loop-graphs on `Fin n` with `n` edges. -/
noncomputable def cycUnicyclic (n : ℕ) : ℕ :=
  Set.ncard {E : Finset (Sym2 (Fin n)) | IsConnChoosable E ∧ ¬ HasLoop E}

/-- A connected functional digraph with no 1-cycles and no 2-cycles. -/
def IsCycUnicyclicFn {V : Type*} [Fintype V] [DecidableEq V] (f : V → V) : Prop :=
  IsNo2CycFn f ∧ (∀ v : V, f v ≠ v) ∧ IsConnLoopGraph (graphOfFn f)

lemma mem_graphOfFn_loop_iff {V : Type*} [Fintype V] [DecidableEq V] (f : V → V) (v : V) :
    s(v, v) ∈ graphOfFn f ↔ f v = v := by
  simp only [graphOfFn, Finset.mem_image, Finset.mem_univ, true_and, Sym2.eq, Sym2.rel_iff',
    Prod.mk.injEq, Prod.swap_prod_mk]
  constructor
  · rintro ⟨u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> exact h1 ▸ h2
  · intro h; exact ⟨v, Or.inl ⟨rfl, h⟩⟩

lemma rootedTreeFn_isNo2CycFn {V : Type*} {p : V → V} (hp : IsRootedTreeFn p) : IsNo2CycFn p := by
  obtain ⟨r, hr, hreach⟩ := hp
  intro u v huv ⟨h1, h2⟩
  have h2iter : ∀ k, p^[k] u = u ∨ p^[k] u = v := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h <;> rw [h]
      · exact Or.inr h1
      · exact Or.inl h2
  obtain ⟨k, hk⟩ := hreach u
  rcases h2iter k with hu | hv
  · rw [hk] at hu
    rw [hu] at hr
    exact huv (h1.symm.trans hr).symm
  · rw [hk] at hv
    rw [hv] at hr
    exact huv (h2.symm.trans hr)

lemma connChoosable_eq_add (n : ℕ) : connChoosable n = rTree n + cycUnicyclic n := by
  classical
  unfold connChoosable rTree cycUnicyclic
  let AllE : Finset (Finset (Sym2 (Fin n))) := Finset.univ.filter IsConnChoosable
  let LoopE : Finset (Finset (Sym2 (Fin n))) := AllE.filter HasLoop
  let NoLoopE : Finset (Finset (Sym2 (Fin n))) := AllE.filter (fun E => ¬ HasLoop E)
  have hAll : (AllE : Set (Finset (Sym2 (Fin n)))) = {E | IsConnChoosable E} := by ext E; simp [AllE]
  have hNoLoop : (NoLoopE : Set (Finset (Sym2 (Fin n)))) = {E | IsConnChoosable E ∧ ¬ HasLoop E} := by
    ext E; simp [NoLoopE, AllE]
  rw [← hAll, ← hNoLoop, Set.ncard_coe_finset, Set.ncard_coe_finset]
  have hsplit : AllE.card = LoopE.card + NoLoopE.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1; ext E; simp only [Finset.mem_union, LoopE, NoLoopE, Finset.mem_filter]; tauto
  rw [hsplit]
  congr 1
  let TSet : Finset (Fin n → Fin n) := Finset.univ.filter IsRootedTreeFn
  have hTSet : (TSet : Set (Fin n → Fin n)) = {p | IsRootedTreeFn p} := by ext p; simp [TSet]
  rw [← hTSet, Set.ncard_coe_finset]
  symm
  apply Finset.card_bij (fun p _ => graphOfFn p)
  · intro p hp
    simp only [TSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨r, hr, hreach⟩ := hp
    simp only [LoopE, AllE, Finset.mem_filter, Finset.mem_univ, true_and, IsConnChoosable]
    have hreach_r : ∀ v : Fin n, loopReach (graphOfFn p) v r := by
      intro v
      obtain ⟨k, hk⟩ := hreach v
      have hstep : ∀ m x, loopReach (graphOfFn p) x (p^[m] x) := by
        intro m
        induction m with
        | zero => intro x; exact Relation.EqvGen.refl x
        | succ m ih =>
          intro x
          rw [Function.iterate_succ_apply]
          exact Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.rel _ _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩))
            (ih (p x))
      rw [← hk]; exact hstep k v
    refine ⟨⟨⟨⟨r⟩, fun u v => Relation.EqvGen.trans _ _ _ (hreach_r u)
        (Relation.EqvGen.symm _ _ (hreach_r v))⟩,
      p, rootedTreeFn_isNo2CycFn ⟨r, hr, hreach⟩, rfl⟩,
      r, (mem_graphOfFn_loop_iff p r).mpr hr⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [TSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    obtain ⟨r₁, hr₁, hreach₁⟩ := hp₁
    obtain ⟨r₂, hr₂, hreach₂⟩ := hp₂
    have hr_eq : r₁ = r₂ := by
      have h1 : s(r₁, r₁) ∈ graphOfFn p₂ := heq ▸ (mem_graphOfFn_loop_iff p₁ r₁).mpr hr₁
      have hp2r1 : p₂ r₁ = r₁ := (mem_graphOfFn_loop_iff p₂ r₁).mp h1
      exact (rootedTreeFn_unique_root hr₂ hreach₂ hp2r1).symm
    subst hr_eq
    have hno2 : IsNo2CycFn p₁ := rootedTreeFn_isNo2CycFn ⟨r₁, hr₁, hreach₁⟩
    have hstep : ∀ k (v : Fin n), p₁^[k] v = r₁ → p₂ v = p₁ v := by
      intro k
      induction k with
      | zero => intro v hv; rw [Function.iterate_zero_apply] at hv; subst hv; rw [hr₁, hr₂]
      | succ k ih =>
        intro v hv
        by_cases hvr : v = r₁
        · subst hvr; rw [hr₁, hr₂]
        · have hmem : s(v, p₁ v) ∈ graphOfFn p₂ :=
            heq ▸ Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
          obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hmem
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hw
          rcases hw with ⟨rfl, h2⟩ | ⟨h1, h2⟩
          · exact h2
          · -- `p₂ (p₁ v) = v`, contradicting `ih (p₁ v)` + `IsNo2CycFn p₁`
            have hih := ih (p₁ v) (by rwa [Function.iterate_succ_apply] at hv)
            have hp2_eq : p₂ (p₁ v) = v := by rw [← h1, h2]
            have hp1_2 : p₁ (p₁ v) = v := hih.symm.trans hp2_eq
            have hne : v ≠ p₁ v := fun h => hvr (rootedTreeFn_unique_root hr₁ hreach₁ h.symm).symm
            exact absurd ⟨rfl, hp1_2⟩ (hno2 v (p₁ v) hne)
    funext v
    obtain ⟨k, hk⟩ := hreach₁ v
    exact (hstep k v hk).symm
  · intro E hE
    simp only [LoopE, AllE, Finset.mem_filter, Finset.mem_univ, true_and, IsConnChoosable] at hE
    obtain ⟨⟨⟨_, hconn⟩, f, hf, rfl⟩, r, hr_mem⟩ := hE
    have hfr : f r = r := (mem_graphOfFn_loop_iff f r).mp hr_mem
    have hreach_f : ∀ u v : Fin n, loopReach (graphOfFn f) u v →
        ((∃ k, f^[k] u = r) ↔ (∃ k, f^[k] v = r)) := by
      intro u v h
      induction h with
      | rel a b hab =>
        obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hab
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hw
        have himp : ∀ x y, f x = y → ((∃ k, f^[k] x = r) ↔ (∃ k, f^[k] y = r)) := by
          intro x y hxy
          constructor
          · rintro ⟨k, hk⟩
            cases k with
            | zero =>
              rw [Function.iterate_zero_apply] at hk
              subst hk; exact ⟨0, hxy.symm.trans hfr⟩
            | succ k =>
              rw [Function.iterate_succ_apply, hxy] at hk
              exact ⟨k, hk⟩
          · rintro ⟨k, hk⟩
            exact ⟨k + 1, by rw [Function.iterate_succ_apply, hxy]; exact hk⟩
        rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact himp _ _ rfl
        · exact (himp _ _ rfl).symm
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    refine ⟨f, ?_, rfl⟩
    simp only [TSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨r, hfr, fun v => (hreach_f v r (hconn v r)).mpr ⟨0, rfl⟩⟩

/-! ### Part 2.5: Periodic orbits and `2 * cycUnicyclic n = |IsCycUnicyclicFn|` -/

/-- Periodic points of `f : V → V`. -/
def PeriodicSet {V : Type*} (f : V → V) : Set V :=
  {v : V | ∃ k : ℕ, 1 ≤ k ∧ f^[k] v = v}

lemma exists_reach_periodic {V : Type*} [Fintype V] (f : V → V) (v : V) :
    ∃ d : ℕ, f^[d] v ∈ PeriodicSet f := by
  have hnotinj : ¬ Function.Injective (fun k : ℕ => f^[k] v) := by
    intro hinj
    have hfin := Finite.of_injective _ hinj
    exact Infinite.not_finite (α := ℕ) hfin
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hij, hne⟩ := hnotinj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨i, j - i, by omega, ?_⟩
    rw [← Function.iterate_add_apply, show j - i + i = j by omega, hij]
  · refine ⟨j, i - j, by omega, ?_⟩
    rw [← Function.iterate_add_apply, show i - j + j = i by omega, hij.symm]

lemma periodic_map {V : Type*} {f : V → V} {v : V} (hv : v ∈ PeriodicSet f) :
    f v ∈ PeriodicSet f := by
  obtain ⟨k, hk, hfk⟩ := hv
  refine ⟨k, hk, ?_⟩
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hfk]

lemma periodic_iter_map {V : Type*} {f : V → V} {v : V} (hv : v ∈ PeriodicSet f) (m : ℕ) :
    f^[m] v ∈ PeriodicSet f := by
  induction m with
  | zero => exact hv
  | succ m ih => rw [Function.iterate_succ_apply']; exact periodic_map ih

lemma periodic_injOn {V : Type*} {f : V → V} : Set.InjOn f (PeriodicSet f) := by
  intro u hu v hv heq
  obtain ⟨k₁, hk₁, hf₁⟩ := hu
  obtain ⟨k₂, hk₂, hf₂⟩ := hv
  have hmul : ∀ m (x : V) (k : ℕ), f^[k] x = x → f^[m * k] x = x := by
    intro m x k hfk
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, Function.iterate_add_apply, hfk, ih]
  have hkpos : 1 ≤ k₁ * k₂ := Nat.mul_pos hk₁ hk₂
  have h1 : f^[k₁ * k₂] u = u := by rw [mul_comm]; exact hmul k₂ u k₁ hf₁
  have h2 : f^[k₁ * k₂] v = v := hmul k₁ v k₂ hf₂
  have hstep : f^[k₁ * k₂ - 1] (f u) = u := by
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hkpos, h1]
  have hstep2 : f^[k₁ * k₂ - 1] (f v) = v := by
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hkpos, h2]
  rw [← hstep, heq, hstep2]

lemma periodic_single_cycle {V : Type*} [Fintype V] [DecidableEq V] {f : V → V}
    (hconn : IsConnLoopGraph (graphOfFn f)) {u v : V}
    (hu : u ∈ PeriodicSet f) (hv : v ∈ PeriodicSet f) :
    ∃ k : ℕ, f^[k] u = v := by
  -- Show the relation `∃ j k, f^[j] a = f^[k] b` is preserved by `loopReach (graphOfFn f)`
  have hmeet : ∀ a b : V, loopReach (graphOfFn f) a b → ∃ j k : ℕ, f^[j] a = f^[k] b := by
    intro a b hr
    induction hr with
    | rel x y hxy =>
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hxy
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hw
      rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨1, 0, rfl⟩
      · exact ⟨0, 1, rfl⟩
    | refl x => exact ⟨0, 0, rfl⟩
    | symm _ _ _ ih => obtain ⟨j, k, hjk⟩ := ih; exact ⟨k, j, hjk.symm⟩
    | trans a b c _ _ ih1 ih2 =>
      obtain ⟨j₁, k₁, h1⟩ := ih1
      obtain ⟨j₂, k₂, h2⟩ := ih2
      refine ⟨j₁ + j₂, k₁ + k₂, ?_⟩
      calc f^[j₁ + j₂] a = f^[j₂] (f^[j₁] a) := by rw [add_comm, Function.iterate_add_apply]
        _ = f^[j₂] (f^[k₁] b) := by rw [h1]
        _ = f^[k₁] (f^[j₂] b) := by rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
        _ = f^[k₁] (f^[k₂] c) := by rw [h2]
        _ = f^[k₁ + k₂] c := by rw [Function.iterate_add_apply]
  obtain ⟨j, k, hjk⟩ := hmeet u v (hconn.2 u v)
  obtain ⟨p, hp, hfp⟩ := hv
  -- Find `m` such that `m * p ≥ k`, then `f^[j + (m * p - k)] u = f^[m * p] v = v`!
  have hmul : ∀ m, f^[m * p] v = v := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, Function.iterate_add_apply, hfp, ih]
  have hmp : k ≤ k * p := Nat.le_mul_of_pos_right k hp
  refine ⟨j + (k * p - k), ?_⟩
  rw [add_comm, Function.iterate_add_apply, hjk, ← Function.iterate_add_apply,
    show k * p - k + k = k * p by omega, hmul k]

lemma two_mul_cycUnicyclic (n : ℕ) :
    2 * cycUnicyclic n = Set.ncard {f : Fin n → Fin n | IsCycUnicyclicFn f} := by
  classical
  unfold cycUnicyclic
  let ESet : Finset (Finset (Sym2 (Fin n))) :=
    Finset.univ.filter (fun E => IsConnChoosable E ∧ ¬ HasLoop E)
  let FSet : Finset (Fin n → Fin n) := Finset.univ.filter IsCycUnicyclicFn
  have hESet : (ESet : Set (Finset (Sym2 (Fin n)))) = {E | IsConnChoosable E ∧ ¬ HasLoop E} := by ext E; simp [ESet]
  have hFSet : (FSet : Set (Fin n → Fin n)) = {f | IsCycUnicyclicFn f} := by ext f; simp [FSet]
  rw [← hESet, ← hFSet, Set.ncard_coe_finset, Set.ncard_coe_finset]
  have hmemESet : ∀ E, E ∈ ESet ↔ IsConnChoosable E ∧ ¬ HasLoop E := fun E => by simp [ESet]
  have hmemFSet : ∀ f, f ∈ FSet ↔ IsCycUnicyclicFn f := fun f => by simp [FSet]
  rw [Finset.card_eq_sum_card_fiberwise (f := graphOfFn) (t := ESet) (fun f hf => by
    rw [Finset.mem_coe, hmemFSet] at hf
    rw [Finset.mem_coe, hmemESet]
    refine ⟨⟨hf.2.2, f, hf.1, rfl⟩, ?_⟩
    rintro ⟨v, hv⟩
    exact hf.2.1 v ((mem_graphOfFn_loop_iff f v).mp hv))]
  have hfiber : ∀ E ∈ ESet, (FSet.filter fun f => graphOfFn f = E).card = 2 := by
    intro E hE
    rw [hmemESet] at hE
    obtain ⟨⟨hconn, f₀, hf₀_no2, rfl⟩, hnoLoop⟩ := hE
    have hf₀_nofix : ∀ v : Fin n, f₀ v ≠ v := fun v hv =>
      hnoLoop ⟨v, (mem_graphOfFn_loop_iff f₀ v).mpr hv⟩
    have hf₀_cyc : IsCycUnicyclicFn f₀ := ⟨hf₀_no2, hf₀_nofix, hconn⟩
    let C : Finset (Fin n) := Finset.univ.filter (fun v => v ∈ PeriodicSet f₀)
    have hmemC : ∀ v, v ∈ C ↔ v ∈ PeriodicSet f₀ := fun v => by simp [C]
    obtain ⟨v₀⟩ := hconn.1
    obtain ⟨d₀, hd₀⟩ := exists_reach_periodic f₀ v₀
    let r₀ : Fin n := f₀^[d₀] v₀
    have hr₀ : r₀ ∈ C := (hmemC _).mpr hd₀
    -- `f₀` is a bijection on `C`, so every `v ∈ C` has a unique preimage `prevC v ∈ C`
    have hC_img : C.image f₀ = C := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        exact (hmemC _).mpr (periodic_map ((hmemC _).mp hu))
      · rw [Finset.card_image_of_injOn (fun u hu v hv heq =>
          periodic_injOn ((hmemC _).mp (Finset.mem_coe.mp hu)) ((hmemC _).mp (Finset.mem_coe.mp hv)) heq)]
    have hex_prev : ∀ v ∈ C, ∃ u ∈ C, f₀ u = v := fun v hv =>
      Finset.mem_image.mp (hC_img.symm ▸ hv)
    let fRev : Fin n → Fin n := fun v =>
      if h : v ∈ C then Classical.choose (hex_prev v h) else f₀ v
    have hfRev_C : ∀ v (hv : v ∈ C), fRev v ∈ C ∧ f₀ (fRev v) = v := by
      intro v hv
      simp only [fRev, hv, ↓reduceDIte]
      exact Classical.choose_spec (hex_prev v hv)
    have hfRev_f₀ : ∀ v (hv : v ∈ C), fRev (f₀ v) = v := by
      intro v hv
      have hfv : f₀ v ∈ C := (hmemC _).mpr (periodic_map ((hmemC _).mp hv))
      have hspec := hfRev_C (f₀ v) hfv
      exact periodic_injOn ((hmemC _).mp hspec.1) ((hmemC _).mp hv) hspec.2
    have hfRev_graph : graphOfFn fRev = graphOfFn f₀ := by
      ext e
      simp only [graphOfFn, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨v, rfl⟩
        by_cases hv : v ∈ C
        · refine ⟨fRev v, ?_⟩
          rw [(hfRev_C v hv).2, Sym2.eq_swap]
        · exact ⟨v, by simp [fRev, hv]⟩
      · rintro ⟨v, rfl⟩
        by_cases hv : v ∈ C
        · refine ⟨f₀ v, ?_⟩
          rw [hfRev_f₀ v hv, Sym2.eq_swap]
        · exact ⟨v, by simp [fRev, hv]⟩
    have hfRev_nofix : ∀ v : Fin n, fRev v ≠ v := by
      intro v hv
      by_cases hvC : v ∈ C
      · have h := (hfRev_C v hvC).2
        rw [hv] at h; exact hf₀_nofix v h
      · simp only [fRev, hvC, ↓reduceDIte] at hv
        exact hf₀_nofix v hv
    have hfRev_no2 : IsNo2CycFn fRev := by
      intro u v huv ⟨h1, h2⟩
      by_cases huC : u ∈ C <;> by_cases hvC : v ∈ C
      · have hfu : f₀ v = u := h1 ▸ (hfRev_C u huC).2
        have hfv : f₀ u = v := h2 ▸ (hfRev_C v hvC).2
        exact hf₀_no2 u v huv ⟨hfv, hfu⟩
      · exact hvC (h1 ▸ (hfRev_C u huC).1)
      · exact huC (h2 ▸ (hfRev_C v hvC).1)
      · simp only [fRev, huC, hvC, ↓reduceDIte] at h1 h2
        exact hf₀_no2 u v huv ⟨h1, h2⟩
    have hfRev_ne : fRev ≠ f₀ := by
      intro heq
      have h1 : fRev (f₀ r₀) = r₀ := hfRev_f₀ r₀ hr₀
      rw [heq] at h1
      exact hf₀_no2 r₀ (f₀ r₀) (hf₀_nofix r₀).symm ⟨rfl, h1⟩
    -- Show the fiber is exactly `{f₀, fRev}`!
    have hfib_eq : FSet.filter (fun f => graphOfFn f = graphOfFn f₀) = {f₀, fRev} := by
      ext g
      simp only [Finset.mem_filter, FSet, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hg, hge⟩
        -- Step 1: `g = f₀` outside `C`
        have hg_out : ∀ v, v ∉ C → g v = f₀ v := by
          intro v hvC
          by_contra hne
          -- Define depth to `C` along `f₀`
          let depth (x : Fin n) : ℕ := Nat.find (exists_reach_periodic f₀ x)
          have hdepth_step : ∀ x, x ∉ C → depth (f₀ x) + 1 = depth x := by
            intro x hx
            have hex1 := exists_reach_periodic f₀ x
            have hex2 := exists_reach_periodic f₀ (f₀ x)
            have hpos : 1 ≤ depth x := by
              by_contra h0
              have : depth x = 0 := by omega
              have hspec := Nat.find_spec hex1
              rw [show Nat.find hex1 = 0 from this, Function.iterate_zero_apply] at hspec
              exact hx ((hmemC x).mpr hspec)
            have hle1 : depth (f₀ x) ≤ depth x - 1 := by
              apply Nat.find_min' hex2
              have hspec := Nat.find_spec hex1
              rwa [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
            have hle2 : depth x ≤ depth (f₀ x) + 1 := by
              apply Nat.find_min' hex1
              rw [Function.iterate_succ_apply]
              exact Nat.find_spec hex2
            omega
          have hstep : ∀ x, x ∉ C → g x ≠ f₀ x →
              g x ∉ C ∧ f₀ (g x) = x ∧ g (g x) ≠ f₀ (g x) := by
            intro x hx hgx
            have hmem : s(x, g x) ∈ graphOfFn f₀ :=
              hge ▸ Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
            obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hmem
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hw
            have hfgx : f₀ (g x) = x := by
              rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact absurd (h1 ▸ h2).symm hgx
              · rw [← h1, h2]
            have hgxC : g x ∉ C := fun h => hx ((hmemC x).mpr (hfgx ▸ periodic_map ((hmemC _).mp h)))
            have hgg : g (g x) ≠ f₀ (g x) := fun h =>
              hg.1 x (g x) (hg.2.1 x).symm ⟨rfl, h.trans hfgx⟩
            exact ⟨hgxC, hfgx, hgg⟩
          have hiter : ∀ k, g^[k] v ∉ C ∧ g (g^[k] v) ≠ f₀ (g^[k] v) ∧
              depth (g^[k] v) = depth v + k := by
            intro k
            induction k with
            | zero => exact ⟨hvC, hne, rfl⟩
            | succ k ih =>
              obtain ⟨h1, h2, h3⟩ := ih
              obtain ⟨ha, hb, hc⟩ := hstep (g^[k] v) h1 h2
              rw [Function.iterate_succ_apply']
              have hd := hdepth_step (g (g^[k] v)) ha
              rw [hb] at hd
              exact ⟨ha, hc, by omega⟩
          -- `depth (g^[k] v) = depth v + k` is injective on `ℕ`, impossible for `Fin n`!
          have hinj : Function.Injective (fun k : ℕ => g^[k] v) := by
            intro k₁ k₂ heq
            dsimp only at heq
            have h1 := (hiter k₁).2.2
            have h2 := (hiter k₂).2.2
            rw [heq] at h1
            omega
          exact Infinite.not_finite (α := ℕ) (Finite.of_injective _ hinj)
        -- Step 2: on `C`, `g` maps `C` into `C` and for every `x ∈ C`, `g x = f₀ x ∨ g x = fRev x`
        have hg_in_C : ∀ x ∈ C, g x = f₀ x ∨ g x = fRev x := by
          intro x hx
          have hmem : s(x, g x) ∈ graphOfFn f₀ :=
            hge ▸ Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
          obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hmem
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hw
          rcases hw with ⟨rfl, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl h2.symm
          · have hfgx : f₀ (g x) = x := by rw [← h1, h2]
            have hgxC : g x ∈ C := by
              by_contra hnot
              have hgg : g (g x) = f₀ (g x) := hg_out (g x) hnot
              exact hg.1 x (g x) (hg.2.1 x).symm ⟨rfl, hgg.trans hfgx⟩
            right
            have hspec := hfRev_C x hx
            exact periodic_injOn ((hmemC _).mp hgxC) ((hmemC _).mp hspec.1) (hfgx.trans hspec.2.symm)
        -- Step 3: `g r₀ = f₀ r₀` implies `g = f₀`; `g r₀ = fRev r₀` implies `g = fRev`
        rcases hg_in_C r₀ hr₀ with hgr | hgr
        · left
          have hC_eq : ∀ k, g (f₀^[k] r₀) = f₀ (f₀^[k] r₀) := by
            intro k
            induction k with
            | zero => exact hgr
            | succ k ih =>
              rw [Function.iterate_succ_apply']
              have hxC : f₀^[k] r₀ ∈ C := (hmemC _).mpr (periodic_iter_map ((hmemC _).mp hr₀) k)
              have hfxC : f₀ (f₀^[k] r₀) ∈ C := (hmemC _).mpr (periodic_map ((hmemC _).mp hxC))
              rcases hg_in_C _ hfxC with h | h
              · exact h
              · rw [hfRev_f₀ _ hxC] at h
                exact absurd ⟨ih, h⟩ (hg.1 (f₀^[k] r₀) (f₀ (f₀^[k] r₀)) (hf₀_nofix _).symm)
          funext v
          by_cases hvC : v ∈ C
          · obtain ⟨k, hk⟩ := periodic_single_cycle hconn ((hmemC _).mp hr₀) ((hmemC _).mp hvC)
            rw [← hk]; exact hC_eq k
          · exact hg_out v hvC
        · right
          have hC_eq : ∀ k, g (fRev^[k] r₀) = fRev (fRev^[k] r₀) := by
            intro k
            induction k with
            | zero => exact hgr
            | succ k ih =>
              rw [Function.iterate_succ_apply']
              have hrev_in : ∀ m, fRev^[m] r₀ ∈ C := by
                intro m; induction m with
                | zero => exact hr₀
                | succ m ihm => rw [Function.iterate_succ_apply']; exact (hfRev_C _ ihm).1
              have hxC := hrev_in k
              have hfxC := (hfRev_C _ hxC).1
              rcases hg_in_C _ hfxC with h | h
              · rw [(hfRev_C _ hxC).2] at h
                exact absurd ⟨ih, h⟩ (hg.1 (fRev^[k] r₀) (fRev (fRev^[k] r₀)) (hfRev_nofix _).symm)
              · exact h
          funext v
          by_cases hvC : v ∈ C
          · -- `fRev` also acts transitively on `C` since `f₀` does and `fRev (f₀ x) = x` on `C`
            obtain ⟨k, hk⟩ := periodic_single_cycle hconn ((hmemC _).mp hvC) ((hmemC _).mp hr₀)
            have hrev_k : ∀ m (x : Fin n), x ∈ C → fRev^[m] (f₀^[m] x) = x := by
              intro m
              induction m with
              | zero => intro x _; rfl
              | succ m ihm =>
                intro x hx
                rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
                  hfRev_f₀ _ ((hmemC _).mpr (periodic_iter_map ((hmemC _).mp hx) m)), ihm x hx]
            have hv_eq : fRev^[k] r₀ = v := by rw [← hk]; exact hrev_k k v hvC
            rw [← hv_eq]; exact hC_eq k
          · simp only [fRev, hvC, ↓reduceDIte]; exact hg_out v hvC
      · rintro (rfl | rfl)
        · exact ⟨hf₀_cyc, rfl⟩
        · exact ⟨⟨hfRev_no2, hfRev_nofix, hfRev_graph.symm ▸ hconn⟩, hfRev_graph⟩
    rw [hfib_eq, Finset.card_pair hfRev_ne.symm]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### Part 2.6: Ordered sequences of rooted trees and `card_cycUnicyclicFn_succ` -/

/-- An ordered sequence of rooted trees on `V`: a rooted forest `p` plus a `Nodup` list of its fixed points. -/
def IsSeqObj {V : Type*} (q : (V → V) × List V) : Prop :=
  IsRootedForestFn q.1 ∧ q.2.Nodup ∧ ∀ v : V, v ∈ q.2 ↔ q.1 v = v

lemma ncard_seqObj_congr {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W) :
    Set.ncard {q : (V → V) × List V | IsSeqObj q} =
    Set.ncard {q : (W → W) × List W | IsSeqObj q} := by
  have hiter : ∀ (p : V → V) m (x : W), (e ∘ p ∘ e.symm)^[m] x = e (p^[m] (e.symm x)) := by
    intro p m; induction m with
    | zero => intro x; simp
    | succ m ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp
  have hiter' : ∀ (p : W → W) m (x : V), (e.symm ∘ p ∘ e)^[m] x = e.symm (p^[m] (e x)) := by
    intro p m; induction m with
    | zero => intro x; simp
    | succ m ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp
  apply Set.ncard_congr (fun q _ => (e ∘ q.1 ∘ e.symm, q.2.map e))
  · rintro ⟨p, L⟩ ⟨hp, hnd, hmem⟩
    dsimp only at hp hnd hmem
    refine ⟨fun w => ?_, hnd.map e.injective, fun w => ?_⟩
    · obtain ⟨k, hk⟩ := hp (e.symm w)
      exact ⟨k, by rw [hiter]; simp [hk]⟩
    · simp only [List.mem_map, Function.comp_apply]
      constructor
      · rintro ⟨v, hv, rfl⟩; simp [(hmem v).mp hv]
      · intro hw
        exact ⟨e.symm w, (hmem _).mpr (e.injective (by simpa using hw)), e.apply_symm_apply w⟩
  · rintro ⟨p₁, L₁⟩ _ ⟨p₂, L₂⟩ _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    apply Prod.ext
    · ext v; exact e.injective (by simpa using congrFun h1 (e v))
    · exact List.map_injective_iff.mpr e.injective h2
  · rintro ⟨p, L⟩ ⟨hp, hnd, hmem⟩
    dsimp only at hp hnd hmem
    refine ⟨(e.symm ∘ p ∘ e, L.map e.symm), ⟨fun v => ?_, hnd.map e.symm.injective, fun v => ?_⟩, ?_⟩
    · obtain ⟨k, hk⟩ := hp (e v)
      exact ⟨k, by rw [hiter']; simp [hk]⟩
    · simp only [List.mem_map, Function.comp_apply]
      constructor
      · rintro ⟨w, hw, rfl⟩; simp [(hmem w).mp hw]
      · intro hv
        exact ⟨e v, (hmem _).mpr (e.symm.injective (by simpa using hv)), e.symm_apply_apply v⟩
    · apply Prod.ext
      · ext w; simp
      · simp [List.map_map]

lemma seqObj_finite {V : Type*} [Fintype V] :
    {q : (V → V) × List V | IsSeqObj q}.Finite := by
  have hsub : {q : (V → V) × List V | IsSeqObj q} ⊆
      Set.univ ×ˢ {L : List V | L.length ≤ Fintype.card V} := by
    rintro ⟨p, L⟩ ⟨_, hnd, _⟩
    exact ⟨Set.mem_univ _, hnd.length_le_card⟩
  refine Set.Finite.subset (Set.Finite.prod Set.finite_univ ?_) hsub
  have : {L : List V | L.length ≤ Fintype.card V} =
      ⋃ k ≤ Fintype.card V, {L : List V | L.length = k} := by
    ext L; simp
  rw [this]
  refine Set.Finite.biUnion (Set.finite_le_nat _) fun k _ => ?_
  have hinj : Function.Injective (fun L : {L : List V // L.length = k} => fun i : Fin k => L.1[i.1]'(by omega)) := by
    intro ⟨L₁, h₁⟩ ⟨L₂, h₂⟩ heq
    apply Subtype.ext
    apply List.ext_getElem (h₁.trans h₂.symm)
    intro i hi₁ hi₂
    exact congrFun heq ⟨i, h₁ ▸ hi₁⟩
  exact Set.finite_coe_iff.mp (Finite.of_injective _ hinj)

lemma ncard_seqObj_eq_seqRT :
    ∀ n : ℕ, Set.ncard {q : (Fin n → Fin n) × List (Fin n) | IsSeqObj q} = seqRT n
  | 0 => by
    have heq : {q : (Fin 0 → Fin 0) × List (Fin 0) | IsSeqObj q} = {(Fin.elim0, [])} := by
      ext ⟨p, L⟩
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨_, _, hmem⟩
        refine ⟨by ext x; exact x.elim0, ?_⟩
        cases L with
        | nil => rfl
        | cons a _ => exact a.elim0
      · rintro ⟨rfl, rfl⟩
        exact ⟨fun x => x.elim0, List.nodup_nil, fun x => x.elim0⟩
    rw [heq, Set.ncard_singleton, seqRT]
  | n + 1 => by
    classical
    simp only [seqRT]
    let QFin : Finset ((Fin (n + 1) → Fin (n + 1)) × List (Fin (n + 1))) :=
      seqObj_finite.toFinset
    have hQFin : (QFin : Set _) = {q : (Fin (n + 1) → Fin (n + 1)) × List (Fin (n + 1)) | IsSeqObj q} :=
      Set.Finite.coe_toFinset _
    rw [← hQFin, Set.ncard_coe_finset]
    let fixOf (p : Fin (n + 1) → Fin (n + 1)) (v : Fin (n + 1)) : Fin (n + 1) :=
      if h : ∃ k, p (p^[k] v) = p^[k] v then p^[Nat.find h] v else 0
    have hfix_spec : ∀ {p : Fin (n + 1) → Fin (n + 1)}, IsRootedForestFn p →
        ∀ v, p (fixOf p v) = fixOf p v ∧ ∃ k, p^[k] v = fixOf p v := by
      intro p hp v
      have hv := hp v
      simp only [fixOf, hv, ↓reduceDIte]
      exact ⟨Nat.find_spec hv, Nat.find hv, rfl⟩
    -- Map `q = (p, r₀ :: rest)` to the component `S = {v | fixOf p v = r₀}` of its first root `r₀`
    let firstComp (q : (Fin (n + 1) → Fin (n + 1)) × List (Fin (n + 1))) : Finset (Fin (n + 1)) :=
      match q.2 with
      | [] => ∅
      | r₀ :: _ => Finset.univ.filter (fun v => fixOf q.1 v = r₀)
    let NonemptyS : Finset (Finset (Fin (n + 1))) := Finset.univ.filter Finset.Nonempty
    rw [Finset.card_eq_sum_card_fiberwise (f := firstComp) (t := NonemptyS) (fun q hq => by
      have hq' : IsSeqObj q := (Set.Finite.mem_toFinset seqObj_finite).mp (Finset.mem_coe.mp hq)
      simp only [Finset.mem_coe, NonemptyS, Finset.mem_filter, Finset.mem_univ, true_and]
      cases hL : q.2 with
      | nil =>
        obtain ⟨k, hk⟩ := hq'.1 0
        have := (hq'.2.2 (q.1^[k] 0)).mpr hk
        rw [hL] at this; simp at this
      | cons r₀ rest =>
        refine ⟨r₀, ?_⟩
        simp only [firstComp, hL, Finset.mem_filter, Finset.mem_univ, true_and]
        have hr₀ : q.1 r₀ = r₀ := (hq'.2.2 r₀).mp (by rw [hL]; simp)
        obtain ⟨hf, m, hm⟩ := hfix_spec hq'.1 r₀
        exact rootedForestFn_unique_fix hm hf (k₂ := 0) rfl hr₀)]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin (n + 1)) => S.card - 1)
      (t := Finset.range (n + 1)) (fun S hS => by
        rw [Finset.mem_range]
        have hle : S.card ≤ n + 1 := by simpa [Fintype.card_fin] using Finset.card_le_univ S
        have hpos : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.mem_filter.mp hS).2
        omega)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have hfiber : ∀ S ∈ NonemptyS.filter (fun S => S.card - 1 = k),
        (QFin.filter fun q => firstComp q = S).card = rTree (k + 1) * seqRT (n - k) := by
      intro S hS
      simp only [Finset.mem_filter, NonemptyS, Finset.mem_univ, true_and] at hS
      have hScard : S.card = k + 1 := by
        have hpos : 1 ≤ S.card := Finset.one_le_card.mpr hS.1
        omega
      have hSc_card : (Sᶜ : Finset (Fin (n + 1))).card = n - k := by
        rw [Finset.card_compl, Fintype.card_fin, hScard]; omega
      let eS : {v : Fin (n + 1) // v ∈ S} ≃ Fin (k + 1) :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])
      let eSc : {v : Fin (n + 1) // v ∉ S} ≃ Fin (n - k) :=
        Fintype.equivFinOfCardEq (by
          have : Fintype.card {v : Fin (n + 1) // v ∉ S} = (Sᶜ : Finset (Fin (n + 1))).card := by
            rw [← Fintype.card_coe]
            exact Fintype.card_congr ⟨fun ⟨v, hv⟩ => ⟨v, Finset.mem_compl.mpr hv⟩,
              fun ⟨v, hv⟩ => ⟨v, Finset.mem_compl.mp hv⟩, fun _ => rfl, fun _ => rfl⟩
          rw [this, hSc_card])
      unfold rTree
      rw [← ncard_seqObj_eq_seqRT (n - k), ← ncard_rootedTreeFn_congr eS, ← ncard_seqObj_congr eSc]
      let TS : Finset ({v : Fin (n + 1) // v ∈ S} → {v : Fin (n + 1) // v ∈ S}) :=
        Finset.univ.filter IsRootedTreeFn
      let QSc : Finset (({v : Fin (n + 1) // v ∉ S} → {v : Fin (n + 1) // v ∉ S}) ×
          List {v : Fin (n + 1) // v ∉ S}) := seqObj_finite.toFinset
      have hTS : (TS : Set ({v : Fin (n + 1) // v ∈ S} → {v : Fin (n + 1) // v ∈ S})) = {p | IsRootedTreeFn p} := by ext p; simp [TS]
      have hQSc : (QSc : Set (({v : Fin (n + 1) // v ∉ S} → {v : Fin (n + 1) // v ∉ S}) ×
          List {v : Fin (n + 1) // v ∉ S})) = {q | IsSeqObj q} := Set.Finite.coe_toFinset _
      rw [← hTS, ← hQSc, Set.ncard_coe_finset, Set.ncard_coe_finset, ← Finset.card_product]
      symm
      apply Finset.card_bij (fun pair _ =>
        (fun v => if h : v ∈ S then (pair.1 ⟨v, h⟩).1 else (pair.2.1 ⟨v, h⟩).1,
         (if h : ∃ r : {v : Fin (n + 1) // v ∈ S}, pair.1 r = r then (Classical.choose h).1 else 0) ::
          pair.2.2.map Subtype.val))
      · rintro ⟨p₁, p₂, L₂⟩ hpair
        simp only [Finset.mem_product, TS, QSc, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.Finite.mem_toFinset] at hpair
        obtain ⟨hp₁, hq₂'⟩ := hpair
        obtain ⟨r₁, hr₁, hreach₁⟩ := hp₁
        have hex_r : ∃ r : {v : Fin (n + 1) // v ∈ S}, p₁ r = r := ⟨r₁, hr₁⟩
        have hr_ch : Classical.choose hex_r = r₁ :=
          (rootedTreeFn_unique_root hr₁ hreach₁ (Classical.choose_spec hex_r)).symm
        let p : Fin (n + 1) → Fin (n + 1) := fun v =>
          if h : v ∈ S then (p₁ ⟨v, h⟩).1 else (p₂ ⟨v, h⟩).1
        have hp_iter_S : ∀ m (v : {x // x ∈ S}), p^[m] v.1 = (p₁^[m] v).1 := by
          intro m; induction m with
          | zero => intro v; rfl
          | succ m ih => intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp [p, (p₁^[m] v).2]
        have hp_iter_Sc : ∀ m (v : {x // x ∉ S}), p^[m] v.1 = (p₂^[m] v).1 := by
          intro m; induction m with
          | zero => intro v; rfl
          | succ m ih => intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp [p, (p₂^[m] v).2]
        have hp_for : IsRootedForestFn p := by
          intro v
          by_cases hv : v ∈ S
          · obtain ⟨m, hm⟩ := hreach₁ ⟨v, hv⟩
            exact ⟨m, by rw [hp_iter_S m ⟨v, hv⟩, hm]; simp [p, r₁.2, hr₁]⟩
          · obtain ⟨m, hm⟩ := hq₂'.1 ⟨v, hv⟩
            dsimp only at hm
            exact ⟨m, by rw [hp_iter_Sc m ⟨v, hv⟩]; simp [p, (p₂^[m] ⟨v, hv⟩).2, hm]⟩
        simp only [Finset.mem_filter, QFin, Set.Finite.mem_toFinset, hex_r, ↓reduceDIte, hr_ch]
        refine ⟨⟨hp_for, ?_, fun v => ?_⟩, ?_⟩
        · rw [List.nodup_cons]
          refine ⟨fun hm => ?_, hq₂'.2.1.map Subtype.val_injective⟩
          obtain ⟨w, _, hw⟩ := List.mem_map.mp hm
          exact w.2 (hw ▸ r₁.2)
        · simp only [List.mem_cons, List.mem_map]
          constructor
          · rintro (rfl | ⟨w, hw, rfl⟩)
            · simp [p, r₁.2, hr₁]
            · simp only [p, w.2, ↓reduceDIte]
              exact congrArg Subtype.val ((hq₂'.2.2 w).mp hw)
          · intro hpv
            by_cases hv : v ∈ S
            · left
              have hp1v : p₁ ⟨v, hv⟩ = ⟨v, hv⟩ := Subtype.ext (by simpa [p, hv] using hpv)
              exact congrArg Subtype.val (rootedTreeFn_unique_root hr₁ hreach₁ hp1v).symm
            · right
              have hp2v : p₂ ⟨v, hv⟩ = ⟨v, hv⟩ := Subtype.ext (by simpa [p, hv] using hpv)
              exact ⟨⟨v, hv⟩, (hq₂'.2.2 ⟨v, hv⟩).mpr hp2v, rfl⟩
        · ext v
          simp only [firstComp, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hv
            by_contra hnot
            obtain ⟨hf, m, hm⟩ := hfix_spec hp_for v
            rw [hv, hp_iter_Sc m ⟨v, hnot⟩] at hm
            exact (p₂^[m] ⟨v, hnot⟩).2 (hm.symm ▸ r₁.2)
          · intro hv
            obtain ⟨hf, m, hm⟩ := hfix_spec hp_for v
            obtain ⟨m₁, hm₁⟩ := hreach₁ ⟨v, hv⟩
            exact rootedForestFn_unique_fix hm hf (k₂ := m₁) (by rw [hp_iter_S m₁ ⟨v, hv⟩, hm₁]) (by simp [p, r₁.2, hr₁])
      · rintro ⟨p₁, p₂, L₂⟩ _ ⟨q₁, q₂, M₂⟩ _ heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        simp only [List.cons.injEq] at h2
        apply Prod.ext
        · funext v; exact Subtype.ext (by simpa [v.2] using congrFun h1 v.1)
        · apply Prod.ext
          · funext v; exact Subtype.ext (by simpa [v.2] using congrFun h1 v.1)
          · exact List.map_injective_iff.mpr Subtype.val_injective h2.2
      · rintro ⟨p, L⟩ hq
        simp only [Finset.mem_filter, QFin, Set.Finite.mem_toFinset] at hq
        obtain ⟨⟨hp_for, hnd, hmemL⟩, hcomp⟩ := hq
        cases hL : L with
        | nil =>
          simp [firstComp, hL] at hcomp
          exact absurd hcomp.symm (Finset.Nonempty.ne_empty hS.1)
        | cons r₀ rest =>
          have hmemS : ∀ v, v ∈ S ↔ fixOf p v = r₀ := fun v => by
            rw [← hcomp]; simp [firstComp, hL]
          have hr₀_fix : p r₀ = r₀ := (hmemL r₀).mp (by rw [hL]; simp)
          have hr₀_S : r₀ ∈ S := (hmemS r₀).mpr (by
            obtain ⟨hf, m, hm⟩ := hfix_spec hp_for r₀
            exact rootedForestFn_unique_fix hm hf (k₂ := 0) rfl hr₀_fix)
          have hfix_step : ∀ v, fixOf p (p v) = fixOf p v := by
            intro v
            obtain ⟨hf1, k1, hk1⟩ := hfix_spec hp_for (p v)
            obtain ⟨hf2, k2, hk2⟩ := hfix_spec hp_for v
            exact rootedForestFn_unique_fix (k₁ := k1 + 1) (by rw [Function.iterate_succ_apply]; exact hk1) hf1 hk2 hf2
          have hp_S : ∀ v ∈ S, p v ∈ S := fun v hv => by rw [hmemS] at hv ⊢; rwa [hfix_step v]
          have hp_Sc : ∀ v ∉ S, p v ∉ S := fun v hv hm => by
            rw [hmemS] at hv hm; rw [hfix_step v] at hm; exact hv hm
          let p₁ : {v : Fin (n + 1) // v ∈ S} → {v : Fin (n + 1) // v ∈ S} := fun v => ⟨p v.1, hp_S v.1 v.2⟩
          let p₂ : {v : Fin (n + 1) // v ∉ S} → {v : Fin (n + 1) // v ∉ S} := fun v => ⟨p v.1, hp_Sc v.1 v.2⟩
          have hp1_iter : ∀ m (v : {x // x ∈ S}), (p₁^[m] v).1 = p^[m] v.1 := by
            intro m; induction m with
            | zero => intro v; rfl
            | succ m ih => intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact congrArg p (ih v)
          have hp2_iter : ∀ m (v : {x // x ∉ S}), (p₂^[m] v).1 = p^[m] v.1 := by
            intro m; induction m with
            | zero => intro v; rfl
            | succ m ih => intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact congrArg p (ih v)
          have hrest_notS : ∀ w ∈ rest, w ∉ S := by
            intro w hw hmS
            have hpw : p w = w := (hmemL w).mp (by rw [hL]; simp [hw])
            have hfw : fixOf p w = w := by
              obtain ⟨hf, m, hm⟩ := hfix_spec hp_for w
              exact rootedForestFn_unique_fix hm hf (k₂ := 0) rfl hpw
            have hwr : w = r₀ := hfw.symm.trans ((hmemS w).mp hmS)
            rw [hL, List.nodup_cons] at hnd
            exact hnd.1 (hwr ▸ hw)
          let L₂ : List {v : Fin (n + 1) // v ∉ S} := rest.attach.map (fun ⟨w, hw⟩ => ⟨w, hrest_notS w hw⟩)
          have hL₂_map : L₂.map Subtype.val = rest := by
            simp [L₂, List.map_map]
          have hp1_tree : IsRootedTreeFn p₁ :=
            ⟨⟨r₀, hr₀_S⟩, Subtype.ext hr₀_fix, fun v => by
              obtain ⟨_, m, hm⟩ := hfix_spec hp_for v.1
              exact ⟨m, Subtype.ext (by rw [hp1_iter, hm, (hmemS v.1).mp v.2])⟩⟩
          refine ⟨(p₁, p₂, L₂), ?_, ?_⟩
          · simp only [Finset.mem_product, TS, Finset.mem_filter, Finset.mem_univ, true_and,
              QSc, Set.Finite.mem_toFinset]
            refine ⟨hp1_tree, fun v => ?_, ?_, fun v => ?_⟩
            · obtain ⟨hf, m, hm⟩ := hfix_spec hp_for v.1
              dsimp only at hf hm
              exact ⟨m, Subtype.ext (by change p (p₂^[m] v).1 = (p₂^[m] v).1; rw [hp2_iter, hm, hf])⟩
            · have hnd_rest : rest.Nodup := by rw [hL, List.nodup_cons] at hnd; exact hnd.2
              rw [← hL₂_map] at hnd_rest
              exact List.Nodup.of_map Subtype.val hnd_rest
            · have hmem_L2 : v ∈ L₂ ↔ v.1 ∈ rest := by
                simp only [← hL₂_map, List.mem_map]
                exact ⟨fun h => ⟨v, h, rfl⟩, fun ⟨w, hw, heq⟩ => (Subtype.ext heq) ▸ hw⟩
              rw [hmem_L2]
              have hv_ne : v.1 ≠ r₀ := fun h => v.2 (h ▸ hr₀_S)
              have h1 := hmemL v.1
              rw [hL, List.mem_cons] at h1
              simp only [hv_ne, false_or] at h1
              exact h1.trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
          · apply Prod.ext
            · ext v; by_cases hv : v ∈ S <;> simp [hv, p₁, p₂]
            · rw [hL₂_map]
              have hex_r : ∃ r : {v : Fin (n + 1) // v ∈ S}, p₁ r = r :=
                ⟨⟨r₀, hr₀_S⟩, by apply Subtype.ext; exact hr₀_fix⟩
              have hch : Classical.choose hex_r = ⟨r₀, hr₀_S⟩ := by
                obtain ⟨r₁, hr₁, hreach₁⟩ := hp1_tree
                have h1 := rootedTreeFn_unique_root hr₁ hreach₁ (Classical.choose_spec hex_r)
                have h2 := rootedTreeFn_unique_root hr₁ hreach₁ (Subtype.ext (show (p₁ ⟨r₀, hr₀_S⟩).1 = r₀ from hr₀_fix))
                exact h1.symm.trans h2
              simp [hex_r, hch]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
    have hcount : (NonemptyS.filter fun S => S.card - 1 = k).card = (n + 1).choose (k + 1) := by
      have heq : NonemptyS.filter (fun S => S.card - 1 = k) =
          (Finset.univ : Finset (Fin (n + 1))).powersetCard (k + 1) := by
        ext S
        simp only [Finset.mem_filter, NonemptyS, Finset.mem_univ, true_and, Finset.mem_powersetCard,
          Finset.subset_univ]
        constructor
        · rintro ⟨hne, hcard⟩; have := Finset.one_le_card.mpr hne; omega
        · intro hcard; exact ⟨Finset.card_pos.mp (by omega), by omega⟩
      rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcount, mul_assoc]

lemma ncard_seqObj_ge2_eq_seqRT2 (n : ℕ) :
    Set.ncard {q : (Fin n → Fin n) × List (Fin n) | IsSeqObj q ∧ 2 ≤ q.2.length} = seqRT2 n := by
  classical
  let QAll : Finset ((Fin n → Fin n) × List (Fin n)) := seqObj_finite.toFinset
  have hQAll : QAll.card = seqRT n := by
    rw [← Set.ncard_coe_finset QAll, Set.Finite.coe_toFinset, ncard_seqObj_eq_seqRT]
  let Q0 := QAll.filter (fun q => q.2.length = 0)
  let Q1 := QAll.filter (fun q => q.2.length = 1)
  let Q2 := QAll.filter (fun q => 2 ≤ q.2.length)
  have hQ2 : (Q2 : Set ((Fin n → Fin n) × List (Fin n))) = {q | IsSeqObj q ∧ 2 ≤ q.2.length} := by
    ext q; simp [Q2, QAll]
  rw [← hQ2, Set.ncard_coe_finset]
  have hpart : QAll.card = Q0.card + Q1.card + Q2.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega),
      ← Finset.card_union_of_disjoint]
    · congr 1; ext q
      simp only [Finset.mem_union, Q0, Q1, Q2, Finset.mem_filter]
      constructor
      · intro hq; by_cases h0 : q.2.length = 0
        · exact Or.inl (Or.inl ⟨hq, h0⟩)
        · by_cases h1 : q.2.length = 1
          · exact Or.inl (Or.inr ⟨hq, h1⟩)
          · exact Or.inr ⟨hq, by omega⟩
      · rintro ((⟨hq, _⟩ | ⟨hq, _⟩) | ⟨hq, _⟩) <;> exact hq
    · exact Finset.disjoint_left.mpr fun q h1 h2 => by
        simp only [Finset.mem_union, Q0, Q1, Q2, Finset.mem_filter] at h1 h2
        omega
  have hQ0 : Q0.card = if n = 0 then 1 else 0 := by
    cases n with
    | zero =>
      have : Q0 = {(Fin.elim0, [])} := by
        ext ⟨p, L⟩
        simp only [Q0, QAll, Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨_, h0⟩; exact ⟨by ext x; exact x.elim0, List.eq_nil_of_length_eq_zero h0⟩
        · rintro ⟨rfl, rfl⟩; exact ⟨⟨fun x => x.elim0, List.nodup_nil, fun x => x.elim0⟩, rfl⟩
      rw [this, Finset.card_singleton]; rfl
    | succ m =>
      have : Q0 = ∅ := by
        ext ⟨p, L⟩
        simp only [Q0, QAll, Finset.mem_filter, Set.Finite.mem_toFinset, Finset.notMem_empty,
          iff_false, not_and]
        intro hq h0
        have hnil := List.eq_nil_of_length_eq_zero h0
        obtain ⟨k, hk⟩ := hq.1 0
        have := (hq.2.2 (p^[k] 0)).mpr hk
        rw [hnil] at this; simp at this
      rw [this, Finset.card_empty]; simp
  have hQ1 : Q1.card = rTree n := by
    unfold rTree
    let TSet : Finset (Fin n → Fin n) := Finset.univ.filter IsRootedTreeFn
    have hTSet : (TSet : Set (Fin n → Fin n)) = {p | IsRootedTreeFn p} := by ext p; simp [TSet]
    rw [← hTSet, Set.ncard_coe_finset]
    apply Finset.card_bij (fun q _ => q.1)
    · rintro ⟨p, L⟩ hq
      simp only [Q1, QAll, Finset.mem_filter, Set.Finite.mem_toFinset, TSet, Finset.mem_univ,
        true_and] at hq ⊢
      obtain ⟨⟨hp_for, _, hmemL⟩, hlen1⟩ := hq
      obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp hlen1
      refine ⟨r, (hmemL r).mp (by simp), fun v => ?_⟩
      obtain ⟨k, hk⟩ := hp_for v
      have := (hmemL (p^[k] v)).mpr hk
      simp only [List.mem_singleton] at this
      exact ⟨k, this⟩
    · rintro ⟨p₁, L₁⟩ h1 ⟨p₂, L₂⟩ h2 heq
      dsimp only at heq
      subst heq
      simp only [Q1, QAll, Finset.mem_filter, Set.Finite.mem_toFinset] at h1 h2
      obtain ⟨r₁, rfl⟩ := List.length_eq_one_iff.mp h1.2
      obtain ⟨r₂, rfl⟩ := List.length_eq_one_iff.mp h2.2
      have : r₁ = r₂ := by
        have := (h2.1.2.2 r₁).mpr ((h1.1.2.2 r₁).mp (by simp))
        simpa using this
      rw [this]
    · intro p hp
      simp only [TSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨r, hr, hreach⟩ := hp
      refine ⟨(p, [r]), ?_, rfl⟩
      simp only [Q1, QAll, Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨⟨fun v => ?_, List.nodup_singleton r, fun v => ?_⟩, rfl⟩
      · obtain ⟨k, hk⟩ := hreach v; exact ⟨k, by dsimp only; rw [hk, hr]⟩
      · simp only [List.mem_singleton]
        exact ⟨fun hv => hv ▸ hr, fun hv => (rootedTreeFn_unique_root hr hreach hv).symm⟩
  unfold seqRT2
  omega

lemma card_cycUnicyclicFn_succ (n : ℕ) :
    Set.ncard {f : Fin (n + 1) → Fin (n + 1) | IsCycUnicyclicFn f} =
      ∑ k ∈ Finset.range (n + 1), n.choose k * rTree (k + 1) * seqRT2 (n - k) := by
  classical
  let FSet : Finset (Fin (n + 1) → Fin (n + 1)) := Finset.univ.filter IsCycUnicyclicFn
  have hFSet : (FSet : Set (Fin (n + 1) → Fin (n + 1))) = {f | IsCycUnicyclicFn f} := by ext f; simp [FSet]
  rw [← hFSet, Set.ncard_coe_finset]
  -- For `f ∈ FSet`, let `entry f v` be the first periodic point reached from `v`
  let entry (f : Fin (n + 1) → Fin (n + 1)) (v : Fin (n + 1)) : Fin (n + 1) :=
    f^[Nat.find (exists_reach_periodic f v)] v
  have hentry_per : ∀ f v, entry f v ∈ PeriodicSet f := fun f v =>
    Nat.find_spec (exists_reach_periodic f v)
  have hentry_of_per : ∀ f v, v ∈ PeriodicSet f → entry f v = v := by
    intro f v hv
    have h0 : Nat.find (exists_reach_periodic f v) = 0 :=
      Nat.eq_zero_of_le_zero (Nat.find_min' (exists_reach_periodic f v) hv)
    simp [entry, h0]
  have hentry_step : ∀ f v, v ∉ PeriodicSet f → entry f (f v) = entry f v := by
    intro f v hv
    let d := Nat.find (exists_reach_periodic f v)
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have hspec := Nat.find_spec (exists_reach_periodic f v)
      rw [show Nat.find (exists_reach_periodic f v) = 0 from hd0] at hspec
      exact hv hspec
    have hmin1 : Nat.find (exists_reach_periodic f (f v)) ≤ d - 1 := by
      apply Nat.find_min' (exists_reach_periodic f (f v))
      have hspec := Nat.find_spec (exists_reach_periodic f v)
      rwa [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hd_pos]
    have hmin2 : d ≤ Nat.find (exists_reach_periodic f (f v)) + 1 := by
      apply Nat.find_min' (exists_reach_periodic f v)
      rw [Function.iterate_succ_apply]
      exact Nat.find_spec (exists_reach_periodic f (f v))
    have hdeq : Nat.find (exists_reach_periodic f (f v)) + 1 = d := by omega
    simp only [entry]
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, hdeq]
  let comp0 (f : Fin (n + 1) → Fin (n + 1)) : Finset (Fin (n + 1)) :=
    Finset.univ.filter (fun v => entry f v = entry f 0)
  let S₀ : Finset (Finset (Fin (n + 1))) := Finset.univ.filter (fun S => (0 : Fin (n + 1)) ∈ S)
  rw [Finset.card_eq_sum_card_fiberwise (f := comp0) (t := S₀) (fun f _ => by simp [S₀, comp0])]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin (n + 1)) => S.card - 1)
    (t := Finset.range (n + 1)) (fun S hS => by
      rw [Finset.mem_range]
      have hle : S.card ≤ n + 1 := by simpa [Fintype.card_fin] using Finset.card_le_univ S
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨0, (Finset.mem_filter.mp hS).2⟩
      omega)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have hfiber : ∀ S ∈ S₀.filter (fun S => S.card - 1 = k),
      (FSet.filter fun f => comp0 f = S).card = rTree (k + 1) * seqRT2 (n - k) := by
    intro S hS
    simp only [Finset.mem_filter, S₀, Finset.mem_univ, true_and] at hS
    have hScard : S.card = k + 1 := by
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨0, hS.1⟩
      omega
    have hSc_card : (Sᶜ : Finset (Fin (n + 1))).card = n - k := by
      rw [Finset.card_compl, Fintype.card_fin, hScard]; omega
    let eS : {v : Fin (n + 1) // v ∈ S} ≃ Fin (k + 1) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])
    let eSc : {v : Fin (n + 1) // v ∉ S} ≃ Fin (n - k) :=
      Fintype.equivFinOfCardEq (by
        have : Fintype.card {v : Fin (n + 1) // v ∉ S} = (Sᶜ : Finset (Fin (n + 1))).card := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr ⟨fun ⟨v, hv⟩ => ⟨v, Finset.mem_compl.mpr hv⟩,
            fun ⟨v, hv⟩ => ⟨v, Finset.mem_compl.mp hv⟩, fun _ => rfl, fun _ => rfl⟩
        rw [this, hSc_card])
    unfold rTree
    rw [← ncard_seqObj_ge2_eq_seqRT2 (n - k), ← ncard_rootedTreeFn_congr eS]
    -- Transport `seqObj ∧ 2 ≤ length` across `eSc`
    have hcongr2 : Set.ncard {q : ({v : Fin (n + 1) // v ∉ S} → {v : Fin (n + 1) // v ∉ S}) ×
          List {v : Fin (n + 1) // v ∉ S} | IsSeqObj q ∧ 2 ≤ q.2.length} =
        Set.ncard {q : (Fin (n - k) → Fin (n - k)) × List (Fin (n - k)) | IsSeqObj q ∧ 2 ≤ q.2.length} := by
      have hiter : ∀ (p : {v // v ∉ S} → {v // v ∉ S}) m (x : Fin (n - k)),
          (eSc ∘ p ∘ eSc.symm)^[m] x = eSc (p^[m] (eSc.symm x)) := by
        intro p m; induction m with
        | zero => intro x; simp
        | succ m ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp
      have hiter' : ∀ (p : Fin (n - k) → Fin (n - k)) m (x : {v // v ∉ S}),
          (eSc.symm ∘ p ∘ eSc)^[m] x = eSc.symm (p^[m] (eSc x)) := by
        intro p m; induction m with
        | zero => intro x; simp
        | succ m ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp
      apply Set.ncard_congr (fun q _ => (eSc ∘ q.1 ∘ eSc.symm, q.2.map eSc))
      · rintro ⟨p, L⟩ ⟨⟨hp, hnd, hmem⟩, hlen⟩
        dsimp only at hp hnd hmem hlen
        refine ⟨⟨fun w => ?_, hnd.map eSc.injective, fun w => ?_⟩, by simpa using hlen⟩
        · obtain ⟨m, hm⟩ := hp (eSc.symm w); exact ⟨m, by rw [hiter]; simp [hm]⟩
        · simp only [List.mem_map, Function.comp_apply]
          exact ⟨fun ⟨v, hv, heq⟩ => heq ▸ by simp [(hmem v).mp hv],
            fun hw => ⟨eSc.symm w, (hmem _).mpr (eSc.injective (by simpa using hw)), eSc.apply_symm_apply w⟩⟩
      · rintro ⟨p₁, L₁⟩ _ ⟨p₂, L₂⟩ _ heq
        apply Prod.ext
        · funext v; exact eSc.injective (by simpa using congrFun (congrArg Prod.fst heq) (eSc v))
        · exact List.map_injective_iff.mpr eSc.injective (congrArg Prod.snd heq)
      · rintro ⟨p, L⟩ ⟨⟨hp, hnd, hmem⟩, hlen⟩
        dsimp only at hp hnd hmem hlen
        refine ⟨(eSc.symm ∘ p ∘ eSc, L.map eSc.symm), ⟨⟨fun v => ?_, hnd.map eSc.symm.injective,
          fun v => ?_⟩, by simpa using hlen⟩, Prod.ext (by ext w; simp) (by simp [List.map_map])⟩
        · obtain ⟨m, hm⟩ := hp (eSc v); exact ⟨m, by rw [hiter']; simp [hm]⟩
        · simp only [List.mem_map, Function.comp_apply]
          exact ⟨fun ⟨w, hw, heq⟩ => heq ▸ by simp [(hmem w).mp hw],
            fun hv => ⟨eSc v, (hmem _).mpr (eSc.symm.injective (by simpa using hv)), eSc.symm_apply_apply v⟩⟩
    rw [← hcongr2]
    let TS : Finset ({v : Fin (n + 1) // v ∈ S} → {v : Fin (n + 1) // v ∈ S}) :=
      Finset.univ.filter IsRootedTreeFn
    let Q2Sc : Finset (({v : Fin (n + 1) // v ∉ S} → {v : Fin (n + 1) // v ∉ S}) ×
        List {v : Fin (n + 1) // v ∉ S}) :=
      (seqObj_finite.subset (t := {q | IsSeqObj q ∧ 2 ≤ q.2.length}) (fun _ h => h.1)).toFinset
    have hTS : (TS : Set ({v : Fin (n + 1) // v ∈ S} → {v : Fin (n + 1) // v ∈ S})) = {p | IsRootedTreeFn p} := by ext p; simp [TS]
    have hQ2Sc : (Q2Sc : Set (({v : Fin (n + 1) // v ∉ S} → {v : Fin (n + 1) // v ∉ S}) ×
        List {v : Fin (n + 1) // v ∉ S})) = {q | IsSeqObj q ∧ 2 ≤ q.2.length} := Set.Finite.coe_toFinset _
    rw [← hTS, ← hQ2Sc, Set.ncard_coe_finset, Set.ncard_coe_finset, ← Finset.card_product]
    -- Helper: cyclic successor in a list `r₀ :: L`
    let cycNext (r₀ : Fin (n + 1)) (L : List (Fin (n + 1))) (x : Fin (n + 1)) : Fin (n + 1) :=
      let cyc := r₀ :: L
      let idx := cyc.idxOf x
      cyc[(idx + 1) % cyc.length]'(Nat.mod_lt _ (by simp [cyc]))
    symm
    apply Finset.card_bij (fun pair _ v =>
      let r₀ : Fin (n + 1) :=
        if h : ∃ r : {x // x ∈ S}, pair.1 r = r then (Classical.choose h).1 else 0
      let L : List (Fin (n + 1)) := pair.2.2.map Subtype.val
      if h : v ∈ S then
        if pair.1 ⟨v, h⟩ = ⟨v, h⟩ then cycNext r₀ L v else (pair.1 ⟨v, h⟩).1
      else
        if pair.2.1 ⟨v, h⟩ = ⟨v, h⟩ then cycNext r₀ L v else (pair.2.1 ⟨v, h⟩).1)
    · rintro ⟨p₁, p₂, L₂⟩ hpair
      simp only [Finset.mem_product, TS, Finset.mem_filter, Finset.mem_univ, true_and,
        Q2Sc, Set.Finite.mem_toFinset] at hpair
      obtain ⟨hp₁, ⟨hp₂, hnd₂, hmem₂⟩, hlen₂⟩ := hpair
      obtain ⟨r₁, hr₁, hreach₁⟩ := hp₁
      have hex_r : ∃ r : {x // x ∈ S}, p₁ r = r := ⟨r₁, hr₁⟩
      have hr_ch : Classical.choose hex_r = r₁ :=
        (rootedTreeFn_unique_root hr₁ hreach₁ (Classical.choose_spec hex_r)).symm
      let L : List (Fin (n + 1)) := L₂.map Subtype.val
      let cyc : List (Fin (n + 1)) := r₁.1 :: L
      have hcyc_len : 3 ≤ cyc.length := by simp [cyc, L]; omega
      have hcyc_nd : cyc.Nodup := by
        rw [List.nodup_cons]
        refine ⟨fun hm => ?_, hnd₂.map Subtype.val_injective⟩
        obtain ⟨w, _, hw⟩ := List.mem_map.mp hm
        exact w.2 (hw ▸ r₁.2)
      let f : Fin (n + 1) → Fin (n + 1) := fun v =>
        if h : v ∈ S then
          if p₁ ⟨v, h⟩ = ⟨v, h⟩ then cycNext r₁.1 L v else (p₁ ⟨v, h⟩).1
        else
          if p₂ ⟨v, h⟩ = ⟨v, h⟩ then cycNext r₁.1 L v else (p₂ ⟨v, h⟩).1
      have hcyc_step : ∀ (i : ℕ) (hi : i < cyc.length),
          f (cyc[i]'hi) = cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) := by
        intro i hi
        have hidx : cyc.idxOf (cyc[i]'hi) = i := idxOf_get_of_nodup hcyc_nd ⟨i, hi⟩
        cases i with
        | zero =>
          simp only [cyc, List.getElem_cons_zero] at hidx ⊢
          simp only [f, r₁.2, ↓reduceDIte, hr₁, ↓reduceIte, cycNext]
          congr 1; simp only [hidx]
        | succ i' =>
          have hi' : i' < L₂.length := by simp [cyc, L] at hi; omega
          have hget : cyc[i' + 1]'hi = (L₂[i']'hi').1 := by simp [cyc, L]
          have hmem : L₂[i']'hi' ∈ L₂ := List.getElem_mem hi'
          have hfix : p₂ (L₂[i']'hi') = L₂[i']'hi' := (hmem₂ _).mp hmem
          rw [hget] at hidx ⊢
          simp only [f, (L₂[i']'hi').2, ↓reduceDIte, hfix, ↓reduceIte, cycNext]
          congr 1; simp only [cyc, hidx]
      have hcyc_iter : ∀ (i m : ℕ) (hi : i < cyc.length),
          f^[m] (cyc[i]'hi) = cyc[(i + m) % cyc.length]'(Nat.mod_lt _ (by omega)) := by
        intro i m hi
        induction m with
        | zero => simp [Nat.mod_eq_of_lt hi]
        | succ m ih =>
          rw [Function.iterate_succ_apply', ih, hcyc_step]
          congr 1
          rw [Nat.mod_add_mod, add_assoc]
      have hper_iff : ∀ v, v ∈ PeriodicSet f ↔ v ∈ cyc := by
        intro v
        constructor
        · intro hv
          -- Every vertex reaches `cyc` via `p₁` or `p₂`, and `f` maps `cyc` into `cyc`
          have hreach_cyc : ∀ x, ∃ d, f^[d] x ∈ cyc := by
            intro x
            by_cases hx : x ∈ S
            · obtain ⟨d, hd⟩ := hreach₁ ⟨x, hx⟩
              have hstep : ∀ m (y : {t // t ∈ S}), p₁^[m] y = r₁ → ∃ j, f^[j] y.1 ∈ cyc := by
                intro m; induction m with
                | zero =>
                  intro y hy
                  rw [Function.iterate_zero_apply] at hy
                  exact ⟨0, by rw [Function.iterate_zero_apply, congrArg Subtype.val hy]; simp [cyc]⟩
                | succ m ihm =>
                  intro y hy
                  by_cases hyf : p₁ y = y
                  · have hyr : y = r₁ := (rootedTreeFn_unique_root hr₁ hreach₁ hyf).symm
                    exact ⟨0, by rw [Function.iterate_zero_apply, congrArg Subtype.val hyr]; simp [cyc]⟩
                  · have hfy : f y.1 = (p₁ y).1 := by simp [f, y.2, hyf]
                    obtain ⟨j, hj⟩ := ihm (p₁ y) (by rwa [Function.iterate_succ_apply] at hy)
                    exact ⟨j + 1, by rw [Function.iterate_succ_apply, hfy]; exact hj⟩
              exact hstep d ⟨x, hx⟩ hd
            · obtain ⟨d, hd⟩ := hp₂ ⟨x, hx⟩
              have hstep : ∀ m (y : {t // t ∉ S}), p₂ (p₂^[m] y) = p₂^[m] y → ∃ j, f^[j] y.1 ∈ cyc := by
                intro m; induction m with
                | zero =>
                  intro y hy
                  refine ⟨0, ?_⟩
                  rw [Function.iterate_zero_apply]
                  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, (hmem₂ y).mpr hy, rfl⟩)
                | succ m ihm =>
                  intro y hy
                  by_cases hyf : p₂ y = y
                  · refine ⟨0, ?_⟩
                    rw [Function.iterate_zero_apply]
                    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, (hmem₂ y).mpr hyf, rfl⟩)
                  · have hfy : f y.1 = (p₂ y).1 := by simp [f, y.2, hyf]
                    obtain ⟨j, hj⟩ := ihm (p₂ y) (by rwa [Function.iterate_succ_apply] at hy)
                    exact ⟨j + 1, by rw [Function.iterate_succ_apply, hfy]; exact hj⟩
              exact hstep d ⟨x, hx⟩ hd
          obtain ⟨d, hd⟩ := hreach_cyc v
          obtain ⟨k, hk, hfk⟩ := hv
          have hmul : ∀ m, f^[m * k] v = v := by
            intro m; induction m with
            | zero => simp
            | succ m ih => rw [Nat.succ_mul, Function.iterate_add_apply, hfk, ih]
          have hle : d ≤ d * k := Nat.le_mul_of_pos_right d hk
          have hfv : f^[d * k - d] (f^[d] v) = v := by
            rw [← Function.iterate_add_apply, show d * k - d + d = d * k by omega, hmul d]
          have hmem_idx : ∃ i, ∃ hi : i < cyc.length, cyc[i]'hi = f^[d] v :=
            List.mem_iff_getElem.mp hd
          obtain ⟨i, hi, hget⟩ := hmem_idx
          rw [← hfv, ← hget, hcyc_iter i (d * k - d) hi]
          exact List.getElem_mem _
        · intro hv
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
          refine ⟨cyc.length, by omega, ?_⟩
          rw [hcyc_iter i cyc.length hi]
          congr 1; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have hf_nofix : ∀ v, f v ≠ v := by
        intro v hv
        have hv_per : v ∈ PeriodicSet f := ⟨1, le_rfl, hv⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hper_iff _).mp hv_per)
        rw [hcyc_step i hi] at hv
        have hidx_eq : (i + 1) % cyc.length = i :=
          congrArg Fin.val ((List.nodup_iff_injective_get.mp hcyc_nd)
            (a₁ := ⟨(i + 1) % cyc.length, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨i, hi⟩) hv)
        have hmod : (i + 1) % cyc.length ≠ i := by
          by_cases h1 : i + 1 < cyc.length
          · rw [Nat.mod_eq_of_lt h1]; omega
          · have : i + 1 = cyc.length := by omega
            rw [this, Nat.mod_self]; omega
        exact hmod hidx_eq
      have hf_no2 : IsNo2CycFn f := by
        intro u v huv ⟨h1, h2⟩
        have hu_per : u ∈ PeriodicSet f := ⟨2, by omega, by simp [Function.iterate_succ_apply, h1, h2]⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hper_iff _).mp hu_per)
        have h2eq : f^[2] (cyc[i]'hi) = cyc[i]'hi := by simp [Function.iterate_succ_apply, h1, h2]
        rw [hcyc_iter i 2 hi] at h2eq
        have hidx_eq : (i + 2) % cyc.length = i :=
          congrArg Fin.val ((List.nodup_iff_injective_get.mp hcyc_nd)
            (a₁ := ⟨(i + 2) % cyc.length, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨i, hi⟩) h2eq)
        have hmod : (i + 2) % cyc.length ≠ i := by
          by_cases h1' : i + 2 < cyc.length
          · rw [Nat.mod_eq_of_lt h1']; omega
          · have : i + 2 - cyc.length < cyc.length := by omega
            have hmod2 : (i + 2) % cyc.length = i + 2 - cyc.length := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt this]
            rw [hmod2]; omega
        exact hmod hidx_eq
      have hf_conn : IsConnLoopGraph (graphOfFn f) := by
        refine ⟨⟨0⟩, fun u v => ?_⟩
        have hstep_reach : ∀ m x, loopReach (graphOfFn f) x (f^[m] x) := by
          intro m; induction m with
          | zero => intro x; exact Relation.EqvGen.refl x
          | succ m ih =>
            intro x; rw [Function.iterate_succ_apply]
            exact Relation.EqvGen.trans _ _ _
              (Relation.EqvGen.rel _ _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)) (ih (f x))
        have hreach_r1 : ∀ x, loopReach (graphOfFn f) x r₁.1 := by
          intro x
          obtain ⟨d, hd⟩ := exists_reach_periodic f x
          obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp ((hper_iff _).mp hd)
          have hback : f^[cyc.length - i] (f^[d] x) = r₁.1 := by
            rw [← hget, hcyc_iter i (cyc.length - i) hi]
            have : (i + (cyc.length - i)) % cyc.length = 0 := by
              rw [show i + (cyc.length - i) = cyc.length by omega, Nat.mod_self]
            trans cyc[0]'(by omega)
            · congr 1
            · rfl
          exact Relation.EqvGen.trans _ _ _ (hstep_reach d x) (hback ▸ hstep_reach (cyc.length - i) (f^[d] x))
        exact Relation.EqvGen.trans _ _ _ (hreach_r1 u) (Relation.EqvGen.symm _ _ (hreach_r1 v))
      have hentry_S : ∀ (x : {t // t ∈ S}), entry f x.1 = r₁.1 := by
        intro x
        obtain ⟨d, hd⟩ := hreach₁ x
        have hstep : ∀ m (y : {t // t ∈ S}), p₁^[m] y = r₁ → entry f y.1 = r₁.1 := by
          intro m; induction m with
          | zero =>
            intro y hy
            have hyr : y = r₁ := hy
            rw [congrArg Subtype.val hyr]
            exact hentry_of_per f r₁.1 ((hper_iff _).mpr (by simp [cyc]))
          | succ m ihm =>
            intro y hy
            by_cases hyf : p₁ y = y
            · have hyr : y = r₁ := (rootedTreeFn_unique_root hr₁ hreach₁ hyf).symm
              rw [congrArg Subtype.val hyr]
              exact hentry_of_per f r₁.1 ((hper_iff _).mpr (by simp [cyc]))
            · have hy_nper : y.1 ∉ PeriodicSet f := by
                rw [hper_iff]
                intro hmem
                rcases List.mem_cons.mp hmem with h | h
                · exact hyf (by have : y = r₁ := Subtype.ext h; rw [this, hr₁])
                · obtain ⟨w, _, hw⟩ := List.mem_map.mp h
                  exact w.2 (hw ▸ y.2)
              have hfy : f y.1 = (p₁ y).1 := by simp [f, y.2, hyf]
              rw [← hentry_step f y.1 hy_nper, hfy]
              exact ihm (p₁ y) (by rwa [Function.iterate_succ_apply] at hy)
        exact hstep d x hd
      have hentry_Sc : ∀ (x : {t // t ∉ S}), entry f x.1 ∉ S := by
        intro x
        obtain ⟨d, hd⟩ := hp₂ x
        have hstep : ∀ m (y : {t // t ∉ S}), p₂ (p₂^[m] y) = p₂^[m] y → entry f y.1 ∉ S := by
          intro m; induction m with
          | zero =>
            intro y hy
            have hy_per : y.1 ∈ PeriodicSet f :=
              (hper_iff _).mpr (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, (hmem₂ y).mpr hy, rfl⟩))
            rw [hentry_of_per f y.1 hy_per]; exact y.2
          | succ m ihm =>
            intro y hy
            by_cases hyf : p₂ y = y
            · have hy_per : y.1 ∈ PeriodicSet f :=
                (hper_iff _).mpr (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, (hmem₂ y).mpr hyf, rfl⟩))
              rw [hentry_of_per f y.1 hy_per]; exact y.2
            · have hy_nper : y.1 ∉ PeriodicSet f := by
                rw [hper_iff]
                intro hmem
                rcases List.mem_cons.mp hmem with h | h
                · exact y.2 (h ▸ r₁.2)
                · obtain ⟨w, hw, hwv⟩ := List.mem_map.mp h
                  have hyw : y = w := Subtype.ext hwv.symm
                  exact hyf (hyw ▸ (hmem₂ w).mp hw)
              have hfy : f y.1 = (p₂ y).1 := by simp [f, y.2, hyf]
              rw [← hentry_step f y.1 hy_nper, hfy]
              exact ihm (p₂ y) (by rwa [Function.iterate_succ_apply] at hy)
        exact hstep d x hd
      have hfn_eq : (fun v =>
          let r₀ : Fin (n + 1) := if h : ∃ r : {x // x ∈ S}, p₁ r = r then (Classical.choose h).1 else 0
          let L' : List (Fin (n + 1)) := L₂.map Subtype.val
          if h : v ∈ S then
            if p₁ ⟨v, h⟩ = ⟨v, h⟩ then cycNext r₀ L' v else (p₁ ⟨v, h⟩).1
          else
            if p₂ ⟨v, h⟩ = ⟨v, h⟩ then cycNext r₀ L' v else (p₂ ⟨v, h⟩).1) = f := by
        ext v; simp [f, hex_r, hr_ch, L]
      rw [hfn_eq]
      simp only [Finset.mem_filter, FSet, Finset.mem_univ, true_and]
      refine ⟨⟨hf_no2, hf_nofix, hf_conn⟩, ?_⟩
      ext v
      simp only [comp0, Finset.mem_filter, Finset.mem_univ, true_and, hentry_S ⟨0, hS.1⟩]
      constructor
      · intro hv; by_contra hnot; exact hentry_Sc ⟨v, hnot⟩ (hv.symm ▸ r₁.2)
      · intro hv; exact hentry_S ⟨v, hv⟩
    · -- Injectivity: recover `p₁`, `p₂`, `L₂` from `f` via `PeriodicSet f`!
      rintro ⟨p₁, p₂, L₂⟩ hpair₁ ⟨q₁, q₂, M₂⟩ hpair₂ heq
      simp only [Finset.mem_product, TS, Finset.mem_filter, Finset.mem_univ, true_and,
        Q2Sc, Set.Finite.mem_toFinset] at hpair₁ hpair₂
      obtain ⟨⟨r₁, hr₁, hreach₁⟩, ⟨hp₂, hnd₂, hmem₂⟩, hlen₂⟩ := hpair₁
      obtain ⟨⟨s₁, hs₁, hreach₁'⟩, ⟨hq₂, hnd₂', hmem₂'⟩, hlen₂'⟩ := hpair₂
      have hex₁ : ∃ r : {x // x ∈ S}, p₁ r = r := ⟨r₁, hr₁⟩
      have hex₂ : ∃ r : {x // x ∈ S}, q₁ r = r := ⟨s₁, hs₁⟩
      have hch₁ : Classical.choose hex₁ = r₁ :=
        (rootedTreeFn_unique_root hr₁ hreach₁ (Classical.choose_spec hex₁)).symm
      have hch₂ : Classical.choose hex₂ = s₁ :=
        (rootedTreeFn_unique_root hs₁ hreach₁' (Classical.choose_spec hex₂)).symm
      -- Both `f₁` and `f₂` have the same `PeriodicSet`, namely `r₁.1 :: L₂.map Subtype.val` and `s₁.1 :: M₂.map Subtype.val`
      let f := fun v =>
        if h : v ∈ S then
          if p₁ ⟨v, h⟩ = ⟨v, h⟩ then cycNext r₁.1 (L₂.map Subtype.val) v else (p₁ ⟨v, h⟩).1
        else
          if p₂ ⟨v, h⟩ = ⟨v, h⟩ then cycNext r₁.1 (L₂.map Subtype.val) v else (p₂ ⟨v, h⟩).1
      let g := fun v =>
        if h : v ∈ S then
          if q₁ ⟨v, h⟩ = ⟨v, h⟩ then cycNext s₁.1 (M₂.map Subtype.val) v else (q₁ ⟨v, h⟩).1
        else
          if q₂ ⟨v, h⟩ = ⟨v, h⟩ then cycNext s₁.1 (M₂.map Subtype.val) v else (q₂ ⟨v, h⟩).1
      have hfg : f = g := by
        funext v; have := congrFun heq v; simpa [f, g, hex₁, hex₂, hch₁, hch₂] using this
      -- Helper: on `f`, `v ∈ PeriodicSet f ↔ v ∈ r₁.1 :: L₂.map Subtype.val`
      have hper_f : ∀ (a₁ : {x // x ∈ S} → {x // x ∈ S}) (ra : {x // x ∈ S})
          (hra : a₁ ra = ra) (hreach_a : ∀ v, ∃ k, a₁^[k] v = ra)
          (a₂ : {x // x ∉ S} → {x // x ∉ S}) (La : List {x // x ∉ S})
          (ha₂ : IsRootedForestFn a₂) (hnda : La.Nodup) (hmema : ∀ v, v ∈ La ↔ a₂ v = v)
          (hlena : 2 ≤ La.length),
          let fa := fun v =>
            if h : v ∈ S then
              if a₁ ⟨v, h⟩ = ⟨v, h⟩ then cycNext ra.1 (La.map Subtype.val) v else (a₁ ⟨v, h⟩).1
            else
              if a₂ ⟨v, h⟩ = ⟨v, h⟩ then cycNext ra.1 (La.map Subtype.val) v else (a₂ ⟨v, h⟩).1
          (∀ v, v ∈ PeriodicSet fa ↔ v ∈ ra.1 :: La.map Subtype.val) ∧
          (∀ (i : ℕ) (hi : i < (ra.1 :: La.map Subtype.val).length),
            fa^[i] ra.1 = (ra.1 :: La.map Subtype.val)[i]'hi) := by
        intro a₁ ra hra hreach_a a₂ La ha₂ hnda hmema hlena fa
        let cyc := ra.1 :: La.map Subtype.val
        have hcyc_nd : cyc.Nodup := by
          rw [List.nodup_cons]
          refine ⟨fun hm => ?_, hnda.map Subtype.val_injective⟩
          obtain ⟨w, _, hw⟩ := List.mem_map.mp hm; exact w.2 (hw ▸ ra.2)
        have hcyc_step : ∀ (i : ℕ) (hi : i < cyc.length),
            fa (cyc[i]'hi) = cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) := by
          intro i hi
          have hidx : cyc.idxOf (cyc[i]'hi) = i := idxOf_get_of_nodup hcyc_nd ⟨i, hi⟩
          cases i with
          | zero =>
            simp only [cyc, List.getElem_cons_zero] at hidx ⊢
            simp only [fa, ra.2, ↓reduceDIte, hra, ↓reduceIte, cycNext]
            congr 1; simp only [hidx]
          | succ i' =>
            have hi' : i' < La.length := by simp [cyc] at hi; omega
            have hget : cyc[i' + 1]'hi = (La[i']'hi').1 := by simp [cyc]
            have hfix : a₂ (La[i']'hi') = La[i']'hi' := (hmema _).mp (List.getElem_mem hi')
            rw [hget] at hidx ⊢
            simp only [fa, (La[i']'hi').2, ↓reduceDIte, hfix, ↓reduceIte, cycNext]
            congr 1; simp only [cyc, hidx]
        have hcyc_iter : ∀ (i m : ℕ) (hi : i < cyc.length),
            fa^[m] (cyc[i]'hi) = cyc[(i + m) % cyc.length]'(Nat.mod_lt _ (by omega)) := by
          intro i m hi; induction m with
          | zero => simp [Nat.mod_eq_of_lt hi]
          | succ m ih => rw [Function.iterate_succ_apply', ih, hcyc_step]; congr 1; rw [Nat.mod_add_mod, add_assoc]
        refine ⟨fun v => ⟨fun hv => ?_, fun hv => ?_⟩, fun i hi => ?_⟩
        · have hreach_cyc : ∃ d, fa^[d] v ∈ cyc := by
            by_cases hx : v ∈ S
            · obtain ⟨d, hd⟩ := hreach_a ⟨v, hx⟩
              have hstep : ∀ m (y : {t // t ∈ S}), a₁^[m] y = ra → ∃ j, fa^[j] y.1 ∈ cyc := by
                intro m; induction m with
                | zero =>
                  intro y hy
                  rw [Function.iterate_zero_apply] at hy
                  exact ⟨0, by rw [Function.iterate_zero_apply, congrArg Subtype.val hy]; simp [cyc]⟩
                | succ m ihm =>
                  intro y hy; by_cases hyf : a₁ y = y
                  · exact ⟨0, by rw [Function.iterate_zero_apply, congrArg Subtype.val (rootedTreeFn_unique_root hra hreach_a hyf).symm]; simp [cyc]⟩
                  · obtain ⟨j, hj⟩ := ihm (a₁ y) (by rwa [Function.iterate_succ_apply] at hy)
                    exact ⟨j + 1, by rw [Function.iterate_succ_apply]; simpa [fa, y.2, hyf] using hj⟩
              exact hstep d ⟨v, hx⟩ hd
            · obtain ⟨d, hd⟩ := ha₂ ⟨v, hx⟩
              have hstep : ∀ m (y : {t // t ∉ S}), a₂ (a₂^[m] y) = a₂^[m] y → ∃ j, fa^[j] y.1 ∈ cyc := by
                intro m; induction m with
                | zero => intro y hy; exact ⟨0, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, (hmema y).mpr hy, rfl⟩)⟩
                | succ m ihm =>
                  intro y hy; by_cases hyf : a₂ y = y
                  · exact ⟨0, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, (hmema y).mpr hyf, rfl⟩)⟩
                  · obtain ⟨j, hj⟩ := ihm (a₂ y) (by rwa [Function.iterate_succ_apply] at hy)
                    exact ⟨j + 1, by rw [Function.iterate_succ_apply]; simpa [fa, y.2, hyf] using hj⟩
              exact hstep d ⟨v, hx⟩ hd
          obtain ⟨d, hd⟩ := hreach_cyc
          obtain ⟨m, hm, hfm⟩ := hv
          have hmul : ∀ t, fa^[t * m] v = v := by
            intro t; induction t with
            | zero => simp
            | succ t ih => rw [Nat.succ_mul, Function.iterate_add_apply, hfm, ih]
          have hle : d ≤ d * m := Nat.le_mul_of_pos_right d hm
          have hfv : fa^[d * m - d] (fa^[d] v) = v := by
            rw [← Function.iterate_add_apply, show d * m - d + d = d * m by omega, hmul d]
          obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hd
          rw [← hfv, ← hget, hcyc_iter i (d * m - d) hi]
          exact List.getElem_mem _
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
          refine ⟨cyc.length, by simp [cyc], ?_⟩
          rw [hcyc_iter i cyc.length hi]; congr 1; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have h := hcyc_iter 0 i (by simp [cyc])
          simpa only [cyc, List.getElem_cons_zero, zero_add, Nat.mod_eq_of_lt hi] using h
      obtain ⟨hper₁, hiter₁⟩ := hper_f p₁ r₁ hr₁ hreach₁ p₂ L₂ hp₂ hnd₂ hmem₂ hlen₂
      obtain ⟨hper₂, hiter₂⟩ := hper_f q₁ s₁ hs₁ hreach₁' q₂ M₂ hq₂ hnd₂' hmem₂' hlen₂'
      have hrs : r₁ = s₁ := by
        have hp1 : r₁.1 ∈ PeriodicSet f := (hper₁ r₁.1).mpr (by simp)
        rw [hfg] at hp1
        have h1 : r₁.1 ∈ s₁.1 :: M₂.map Subtype.val := (hper₂ r₁.1).mp hp1
        rcases List.mem_cons.mp h1 with h | h
        · exact Subtype.ext h
        · obtain ⟨w, _, hw⟩ := List.mem_map.mp h; exact absurd (hw ▸ r₁.2) w.2
      have hlen_eq : (r₁.1 :: L₂.map Subtype.val).length = (s₁.1 :: M₂.map Subtype.val).length := by
        have hndA : (r₁.1 :: L₂.map Subtype.val).Nodup := by
          rw [List.nodup_cons]
          exact ⟨fun hm => by obtain ⟨w, _, hw⟩ := List.mem_map.mp hm; exact w.2 (hw ▸ r₁.2),
            hnd₂.map Subtype.val_injective⟩
        have hndB : (s₁.1 :: M₂.map Subtype.val).Nodup := by
          rw [List.nodup_cons]
          exact ⟨fun hm => by obtain ⟨w, _, hw⟩ := List.mem_map.mp hm; exact w.2 (hw ▸ s₁.2),
            hnd₂'.map Subtype.val_injective⟩
        have hfs : (r₁.1 :: L₂.map Subtype.val).toFinset = (s₁.1 :: M₂.map Subtype.val).toFinset := by
          ext v; simp only [List.mem_toFinset, ← hper₁, ← hper₂]
          change v ∈ PeriodicSet f ↔ v ∈ PeriodicSet g
          rw [hfg]
        rw [← List.toFinset_card_of_nodup hndA, ← List.toFinset_card_of_nodup hndB, hfs]
      have hcyc_eq : r₁.1 :: L₂.map Subtype.val = s₁.1 :: M₂.map Subtype.val := by
        apply List.ext_getElem hlen_eq
        intro i hi₁ hi₂
        rw [← hiter₁ i hi₁, ← hiter₂ i hi₂]
        change f^[i] r₁.1 = g^[i] s₁.1
        rw [hfg, hrs]
      have hLM : L₂ = M₂ := by
        simp only [List.cons.injEq] at hcyc_eq
        exact List.map_injective_iff.mpr Subtype.val_injective hcyc_eq.2
      apply Prod.ext
      · funext v
        dsimp only
        by_cases hv : v = r₁
        · subst hv; rw [hr₁, hrs, hs₁]
        · have h1 : p₁ v ≠ v := fun h => hv (rootedTreeFn_unique_root hr₁ hreach₁ h).symm
          have h2 : q₁ v ≠ v := fun h => hv (hrs ▸ (rootedTreeFn_unique_root hs₁ hreach₁' h).symm)
          have := congrFun hfg v.1
          simp only [f, g, v.2, ↓reduceDIte, h1, h2, ↓reduceIte] at this
          exact Subtype.ext this
      · refine Prod.ext ?_ hLM
        funext v
        by_cases hv : v ∈ L₂
        · rw [(hmem₂ v).mp hv, (hmem₂' v).mp (hLM ▸ hv)]
        · have h1 : p₂ v ≠ v := fun h => hv ((hmem₂ v).mpr h)
          have h2 : q₂ v ≠ v := fun h => hv (hLM ▸ (hmem₂' v).mpr h)
          have := congrFun hfg v.1
          simp only [f, g, v.2, ↓reduceDIte, h1, h2, ↓reduceIte] at this
          exact Subtype.ext this
    · -- Surjectivity: given `f ∈ FSet` with `comp0 f = S`, construct `(p₁, p₂, L₂)`!
      intro f hf
      simp only [Finset.mem_filter, FSet, Finset.mem_univ, true_and] at hf
      obtain ⟨⟨hf_no2, hf_nofix, hf_conn⟩, hcomp⟩ := hf
      have hmemS : ∀ v, v ∈ S ↔ entry f v = entry f 0 := fun v => by
        rw [← hcomp]; simp [comp0]
      let r₀ : Fin (n + 1) := entry f 0
      have hr₀_per : r₀ ∈ PeriodicSet f := hentry_per f 0
      have hr₀_S : r₀ ∈ S := (hmemS r₀).mpr (hentry_of_per f r₀ hr₀_per)
      -- Minimum period `m ≥ 3` of `r₀`
      let m := Nat.find hr₀_per
      have hm_spec : 1 ≤ m ∧ f^[m] r₀ = r₀ := Nat.find_spec hr₀_per
      have hm_ge3 : 3 ≤ m := by
        by_contra hlt
        have : m = 1 ∨ m = 2 := by omega
        rcases this with hm1 | hm2
        · exact hf_nofix r₀ (by simpa [hm1] using hm_spec.2)
        · have h2 : f (f r₀) = r₀ := by simpa [hm2] using hm_spec.2
          exact hf_no2 r₀ (f r₀) (hf_nofix r₀).symm ⟨rfl, h2⟩
      have hcyc_inj : ∀ i j, i < m → j < m → f^[i] r₀ = f^[j] r₀ → i = j := by
        intro i j hi hj hij
        by_contra hne
        wlog hlt : i < j generalizing i j
        · exact this j i hj hi hij.symm (Ne.symm hne) (by omega)
        have hper_ji : 1 ≤ j - i ∧ f^[j - i] r₀ = r₀ := by
          refine ⟨by omega, ?_⟩
          have hstep : f^[i] (f^[j - i] r₀) = f^[i] r₀ := by
            rw [← Function.iterate_add_apply, show i + (j - i) = j by omega, hij]
          -- `f^[i]` is injective on `PeriodicSet f`
          have hiter_inj : ∀ t, Set.InjOn (f^[t]) (PeriodicSet f) := by
            intro t; induction t with
            | zero => intro a _ b _ h; exact h
            | succ t iht =>
              intro a ha b hb h
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
              exact iht ha hb (periodic_injOn (periodic_iter_map ha t) (periodic_iter_map hb t) h)
          exact hiter_inj i (periodic_iter_map hr₀_per _) hr₀_per hstep
        have := Nat.find_min' hr₀_per hper_ji
        omega
      -- Build `p₁`, `p₂`, `L₂`
      let p : Fin (n + 1) → Fin (n + 1) := fun v => if v ∈ PeriodicSet f then v else f v
      have hp_S : ∀ v ∈ S, p v ∈ S := fun v hv => by
        by_cases hper : v ∈ PeriodicSet f
        · simp [p, hper, hv]
        · simp only [p, hper, ↓reduceIte]
          rw [hmemS] at hv ⊢; rwa [hentry_step f v hper]
      have hp_Sc : ∀ v ∉ S, p v ∉ S := fun v hv hm => by
        by_cases hper : v ∈ PeriodicSet f
        · simp only [p, hper, ↓reduceIte] at hm; exact hv hm
        · simp only [p, hper, ↓reduceIte] at hm
          rw [hmemS] at hv hm; rw [hentry_step f v hper] at hm; exact hv hm
      let p₁ : {v : Fin (n + 1) // v ∈ S} → {v : Fin (n + 1) // v ∈ S} := fun v => ⟨p v.1, hp_S v.1 v.2⟩
      let p₂ : {v : Fin (n + 1) // v ∉ S} → {v : Fin (n + 1) // v ∉ S} := fun v => ⟨p v.1, hp_Sc v.1 v.2⟩
      have hp_reach : ∀ v, p^[Nat.find (exists_reach_periodic f v)] v = entry f v := by
        intro v
        have hstep : ∀ d x, d ≤ Nat.find (exists_reach_periodic f x) → p^[d] x = f^[d] x := by
          intro d; induction d with
          | zero => intro x _; rfl
          | succ d ih =>
            intro x hd
            have hx_nper : x ∉ PeriodicSet f := fun h => by
              have := Nat.find_min' (exists_reach_periodic f x) (m := 0) h; omega
            have hpx : p x = f x := by simp [p, hx_nper]
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hpx]
            apply ih (f x)
            have hle : Nat.find (exists_reach_periodic f x) ≤ Nat.find (exists_reach_periodic f (f x)) + 1 := by
              apply Nat.find_min' (exists_reach_periodic f x)
              rw [Function.iterate_succ_apply]; exact Nat.find_spec (exists_reach_periodic f (f x))
            omega
        exact hstep _ v le_rfl
      have hp1_iter : ∀ d (v : {x // x ∈ S}), (p₁^[d] v).1 = p^[d] v.1 := by
        intro d; induction d with
        | zero => intro v; rfl
        | succ d ih => intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact congrArg p (ih v)
      have hp2_iter : ∀ d (v : {x // x ∉ S}), (p₂^[d] v).1 = p^[d] v.1 := by
        intro d; induction d with
        | zero => intro v; rfl
        | succ d ih => intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact congrArg p (ih v)
      have hf_notS : ∀ i, 1 ≤ i → i < m → f^[i] r₀ ∉ S := by
        intro i hi1 him hmem
        have hper := periodic_iter_map hr₀_per i
        have heq := (hentry_of_per f _ hper).symm.trans ((hmemS _).mp hmem)
        have h0 := hcyc_inj i 0 him (by omega) heq
        omega
      let L₂ : List {v : Fin (n + 1) // v ∉ S} :=
        (List.finRange (m - 1)).map (fun i => ⟨f^[i.1 + 1] r₀, hf_notS (i.1 + 1) (by omega) (by omega)⟩)
      have hp1_tree : IsRootedTreeFn p₁ :=
        ⟨⟨r₀, hr₀_S⟩, Subtype.ext (by simp [p₁, p, hr₀_per]), fun v =>
          ⟨Nat.find (exists_reach_periodic f v.1),
            Subtype.ext (by rw [hp1_iter, hp_reach, (hmemS v.1).mp v.2])⟩⟩
      have hcyc_full : ∀ v, v ∈ PeriodicSet f ↔ ∃ i < m, f^[i] r₀ = v := by
        intro v
        constructor
        · intro hv
          obtain ⟨j, hj⟩ := periodic_single_cycle hf_conn hr₀_per hv
          refine ⟨j % m, Nat.mod_lt j (by omega), ?_⟩
          have hdiv : f^[m * (j / m)] r₀ = r₀ := by
            induction (j / m) with
            | zero => simp
            | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hm_spec.2, ih]
          calc f^[j % m] r₀ = f^[j % m] (f^[m * (j / m)] r₀) := by rw [hdiv]
            _ = f^[j % m + m * (j / m)] r₀ := (Function.iterate_add_apply _ _ _ _).symm
            _ = f^[j] r₀ := by congr 1; have := Nat.div_add_mod j m; omega
            _ = v := hj
        · rintro ⟨i, _, rfl⟩; exact periodic_iter_map hr₀_per i
      refine ⟨(p₁, p₂, L₂), ?_, ?_⟩
      · simp only [Finset.mem_product, TS, Finset.mem_filter, Finset.mem_univ, true_and,
          Q2Sc, Set.Finite.mem_toFinset]
        refine ⟨hp1_tree, ⟨fun v => ?_, ?_, fun v => ?_⟩, by simp [L₂]; omega⟩
        · refine ⟨Nat.find (exists_reach_periodic f v.1), Subtype.ext ?_⟩
          change p (p₂^[Nat.find (exists_reach_periodic f v.1)] v).1 = _
          rw [hp2_iter, hp_reach]
          simp [p, hentry_per f v.1]
        · apply List.Nodup.map _ (List.nodup_finRange (m - 1))
          intro i j hij
          have hval := congrArg Subtype.val hij
          have := hcyc_inj (i.1 + 1) (j.1 + 1) (by omega) (by omega) hval
          exact Fin.ext (by omega)
        · simp only [L₂, List.mem_map, List.mem_finRange, true_and]
          constructor
          · rintro ⟨i, rfl⟩
            exact Subtype.ext (by simp only [p₂, p, periodic_iter_map hr₀_per (i.1 + 1), ↓reduceIte])
          · intro hpv
            have hv_per : v.1 ∈ PeriodicSet f := by
              by_contra hnot
              have hfv : f v.1 = v.1 := by simpa [p₂, p, hnot] using congrArg Subtype.val hpv
              exact hf_nofix v.1 hfv
            obtain ⟨i, him, hi⟩ := (hcyc_full v.1).mp hv_per
            have hi_pos : 1 ≤ i := by
              by_contra h0; have hi0 : i = 0 := by omega
              subst hi0; exact v.2 (hi ▸ hr₀_S)
            exact ⟨⟨i - 1, by omega⟩, Subtype.ext (by simpa [show i - 1 + 1 = i by omega] using hi)⟩
      · have hex_r : ∃ r : {x // x ∈ S}, p₁ r = r := ⟨⟨r₀, hr₀_S⟩, Subtype.ext (by simp [p₁, p, hr₀_per])⟩
        have hch : Classical.choose hex_r = ⟨r₀, hr₀_S⟩ := by
          obtain ⟨r₁, hr₁, hreach₁⟩ := hp1_tree
          have h1 := rootedTreeFn_unique_root hr₁ hreach₁ (Classical.choose_spec hex_r)
          have h2 := rootedTreeFn_unique_root hr₁ hreach₁ (r₂ := ⟨r₀, hr₀_S⟩) (Subtype.ext (by simp [p₁, p, hr₀_per]))
          exact h1.symm.trans h2
        let cyc := r₀ :: L₂.map Subtype.val
        have hcyc_len : cyc.length = m := by simp [cyc, L₂]; omega
        have hcyc_get : ∀ (i : ℕ) (hi : i < cyc.length), cyc[i]'hi = f^[i] r₀ := by
          intro i hi
          cases i with
          | zero => rfl
          | succ i' => simp [cyc, L₂]
        have hcyc_nd : cyc.Nodup := by
          rw [List.nodup_iff_injective_get]
          intro i j hij
          rw [List.get_eq_getElem, List.get_eq_getElem, hcyc_get i.1 i.2, hcyc_get j.1 j.2] at hij
          exact Fin.ext (hcyc_inj i.1 j.1 (hcyc_len ▸ i.2) (hcyc_len ▸ j.2) hij)
        funext v
        simp only [hex_r, ↓reduceDIte, hch]
        by_cases hv_per : v ∈ PeriodicSet f
        · obtain ⟨i, him, rfl⟩ := (hcyc_full v).mp hv_per
          have hi : i < cyc.length := hcyc_len.symm ▸ him
          have hidx : cyc.idxOf (f^[i] r₀) = i := by
            rw [← hcyc_get i hi]; exact idxOf_get_of_nodup hcyc_nd ⟨i, hi⟩
          have hnext : cycNext r₀ (L₂.map Subtype.val) (f^[i] r₀) = f (f^[i] r₀) := by
            simp only [cycNext, show r₀ :: L₂.map Subtype.val = cyc from rfl, hidx, hcyc_get]
            by_cases h1 : i + 1 < m
            · have : (i + 1) % cyc.length = i + 1 := by rw [hcyc_len, Nat.mod_eq_of_lt h1]
              rw [this, Function.iterate_succ_apply']
            · have hm1 : i + 1 = m := by omega
              have : (i + 1) % cyc.length = 0 := by rw [hcyc_len, hm1, Nat.mod_self]
              rw [this, Function.iterate_zero_apply, ← Function.iterate_succ_apply' f i r₀,
                Nat.succ_eq_add_one, hm1, hm_spec.2]
          by_cases hvS : f^[i] r₀ ∈ S
          · simp only [hvS, ↓reduceDIte, p₁, p, hv_per, ↓reduceIte, hnext]
          · simp only [hvS, ↓reduceDIte, p₂, p, hv_per, ↓reduceIte, hnext]
        · by_cases hvS : v ∈ S
          · have hne : p₁ ⟨v, hvS⟩ ≠ ⟨v, hvS⟩ := fun h =>
              hf_nofix v (by simpa [p₁, p, hv_per] using congrArg Subtype.val h)
            simp [hvS, hne, p₁, p, hv_per, hf_nofix v]
          · have hne : p₂ ⟨v, hvS⟩ ≠ ⟨v, hvS⟩ := fun h =>
              hf_nofix v (by simpa [p₂, p, hv_per] using congrArg Subtype.val h)
            simp [hvS, hne, p₂, p, hv_per, hf_nofix v]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  have hcount : (S₀.filter fun S => S.card - 1 = k).card = n.choose k := by
    trans ((Finset.univ.erase (0 : Fin (n + 1))).powersetCard k).card
    · apply Finset.card_bij (fun S _ => S.erase 0)
      · intro S hS
        simp only [Finset.mem_filter, S₀, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hS ⊢
        refine ⟨fun v hv => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1, Finset.mem_univ v⟩, ?_⟩
        rw [Finset.card_erase_of_mem hS.1, hS.2]
      · intro S₁ hS₁ S₂ hS₂ heq
        simp only [Finset.mem_filter, S₀, Finset.mem_univ, true_and] at hS₁ hS₂
        rw [← Finset.insert_erase hS₁.1, ← Finset.insert_erase hS₂.1, heq]
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        have h0T : (0 : Fin (n + 1)) ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
        refine ⟨insert 0 T, ?_, Finset.erase_insert h0T⟩
        simp only [Finset.mem_filter, S₀, Finset.mem_univ, true_and]
        exact ⟨Finset.mem_insert_self _ _, by rw [Finset.card_insert_of_notMem h0T, hT.2]; omega⟩
    · rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]; simp
  rw [hcount, mul_assoc]

/-! ### Part 2.7: Final e.g.f. derivation and main theorem -/

open PowerSeries in
theorem egf_choosable_eq (T E : PowerSeries ℚ)
    (hT0 : constantCoeff T = 0) (hT : T = X * PowerSeries.subst T (exp ℚ))
    (hE0 : constantCoeff E = 1)
    (hE : E ^ 2 * (1 - T) = PowerSeries.subst (T - PowerSeries.C (1 / 2 : ℚ) * T ^ 2) (exp ℚ)) :
    egf choosable = E := by
  have hRT : egf rTree = T := egf_rTree_eq_T hT0 hT
  let A := egf choosable
  let U := egf connChoosable
  let C := egf cycUnicyclic
  have hA0 : constantCoeff A = 1 := by simp [A, constantCoeff_egf, choosable_zero]
  have hA_ode : d⁄dX ℚ A = d⁄dX ℚ U * A := egf_ode_of_rec choosable_succ
  have hU_eq : U = T + C := by
    rw [← hRT]
    ext n
    rw [coeff_egf, map_add, coeff_egf, coeff_egf, connChoosable_eq_add n, Nat.cast_add, add_div]
  have h2C_ode : d⁄dX ℚ (2 * C) = d⁄dX ℚ T * egf seqRT2 := by
    rw [← hRT]
    ext n
    rw [coeff_derivative]
    have hcoeff2C : coeff (n + 1) (2 * C) = (2 * cycUnicyclic (n + 1) : ℚ) / (Nat.factorial (n + 1) : ℚ) := by
      rw [show (2 : PowerSeries ℚ) = PowerSeries.C 2 from rfl, coeff_C_mul, coeff_egf]
      push_cast; ring
    have hfac : ((Nat.factorial (n + 1) : ℕ) : ℚ) = (n + 1 : ℚ) * (Nat.factorial n : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hlhs : ((2 * cycUnicyclic (n + 1) : ℚ) / (Nat.factorial (n + 1) : ℚ)) * ((n : ℚ) + 1) =
        (2 * cycUnicyclic (n + 1) : ℚ) / (Nat.factorial n : ℚ) := by
      rw [hfac]
      have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
      have hfn : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp
    have hrec : 2 * cycUnicyclic (n + 1) =
        ∑ k ∈ Finset.range (n + 1), n.choose k * rTree (k + 1) * seqRT2 (n - k) := by
      rw [two_mul_cycUnicyclic, card_cycUnicyclicFn_succ]
    rw [hcoeff2C, hlhs, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hrecQ : (2 * cycUnicyclic (n + 1) : ℚ) =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * (rTree (k + 1) : ℚ) * (seqRT2 (n - k) : ℚ) := by
      exact_mod_cast hrec
    rw [hrecQ, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [coeff_derivative, coeff_egf, coeff_egf]
    have hck : (rTree (k + 1) : ℚ) / (Nat.factorial (k + 1) : ℚ) * ((k : ℚ) + 1) =
        (rTree (k + 1) : ℚ) / (Nat.factorial k : ℚ) := by
      rw [Nat.factorial_succ]; push_cast
      have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
      have hfk : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp
    rw [hck]
    have hch : (n.choose k : ℚ) * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ) =
        (Nat.factorial n : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ hk)
    have hfn : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfk : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfnk : (Nat.factorial (n - k) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    field_simp
    linear_combination (rTree (k + 1) : ℚ) * (seqRT2 (n - k) : ℚ) * hch
  have h1subT : (1 - T) * egf seqRT = 1 := hRT ▸ one_sub_T_mul_egf_seqRT
  have hseq2 : egf seqRT2 = egf seqRT - 1 - T := hRT ▸ egf_seqRT2_eq
  have h2U_rel : (1 - T) * (2 * d⁄dX ℚ U) = d⁄dX ℚ T * ((1 - T) ^ 2 + 1) := by
    have h2C_deriv : d⁄dX ℚ (2 * C) = 2 * d⁄dX ℚ C := by
      rw [show (2 : PowerSeries ℚ) = PowerSeries.C 2 from rfl, Derivation.leibniz,
        smul_eq_mul, smul_eq_mul, derivative_C, mul_zero, add_zero]
    have hU' : 2 * d⁄dX ℚ U = 2 * d⁄dX ℚ T + d⁄dX ℚ (2 * C) := by
      rw [hU_eq, map_add, h2C_deriv]; ring
    rw [hU', h2C_ode, hseq2]
    linear_combination d⁄dX ℚ T * h1subT
  -- Differentiate `A^2 * (1 - T)`!
  have hA2_ode : d⁄dX ℚ (A ^ 2 * (1 - T)) = ((1 - T) * d⁄dX ℚ T) * (A ^ 2 * (1 - T)) := by
    have h1 : d⁄dX ℚ (A ^ 2 * (1 - T)) =
        d⁄dX ℚ (A ^ 2) * (1 - T) + A ^ 2 * d⁄dX ℚ (1 - T) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    have h2 : d⁄dX ℚ (A ^ 2) = 2 * A * d⁄dX ℚ A := by
      rw [pow_two, Derivation.leibniz, smul_eq_mul]; ring
    have h3 : d⁄dX ℚ (1 - T) = - d⁄dX ℚ T := by
      rw [map_sub, derivative_one, zero_sub]
    rw [h1, h2, h3, hA_ode]
    linear_combination A ^ 2 * h2U_rel
  -- Differentiate `H = subst (T - C (1 / 2) * T ^ 2) (exp ℚ)`!
  let g : PowerSeries ℚ := T - PowerSeries.C (1 / 2 : ℚ) * T ^ 2
  have hg0 : constantCoeff g = 0 := by
    simp [g, hT0]
  have hH := subst_exp_ode hg0
  have hg' : d⁄dX ℚ g = (1 - T) * d⁄dX ℚ T := by
    have hT2' : d⁄dX ℚ (T ^ 2) = 2 * T * d⁄dX ℚ T := by
      rw [pow_two, Derivation.leibniz, smul_eq_mul]; ring
    have hC' : d⁄dX ℚ (PowerSeries.C (1 / 2 : ℚ) * T ^ 2) = T * d⁄dX ℚ T := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_C, mul_zero, add_zero, hT2']
      have hhalf : PowerSeries.C (1 / 2 : ℚ) * (2 : PowerSeries ℚ) = 1 := by
        rw [show (2 : PowerSeries ℚ) = PowerSeries.C 2 from rfl, ← map_mul]; norm_num
      linear_combination T * d⁄dX ℚ T * hhalf
    rw [show d⁄dX ℚ g = d⁄dX ℚ T - d⁄dX ℚ (PowerSeries.C (1 / 2 : ℚ) * T ^ 2) from map_sub _ _ _, hC']
    ring
  have hA2_0 : constantCoeff (A ^ 2 * (1 - T)) = 1 := by
    simp [hA0, hT0]
  have hA2_eq : A ^ 2 * (1 - T) = PowerSeries.subst g (exp ℚ) :=
    ode_unique hA2_ode (hg' ▸ hH.2) (hA2_0.trans hH.1.symm)
  have hsq : (A ^ 2 - E ^ 2) * (1 - T) = 0 := by
    linear_combination hA2_eq - hE
  have h1T_unit : IsUnit (1 - T) := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hT0])
  have hA2_E2 : A ^ 2 = E ^ 2 := by
    have : A ^ 2 - E ^ 2 = 0 := h1T_unit.mul_left_eq_zero.mp hsq
    exact sub_eq_zero.mp this
  have hdiff : (A - E) * (A + E) = 0 := by linear_combination hA2_E2
  have hAE_unit : IsUnit (A + E) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hA0, hE0])
  exact sub_eq_zero.mp (hAE_unit.mul_left_eq_zero.mp hdiff)

end OMA.A333331Proof

open OMA.A333331Proof OMA.S_oeis_a333331 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a333331.main := by
  refine ⟨fun n _ => a_eq_choosable n, fun T E hT0 hT hE0 hE n _ => ?_⟩
  rw [a_eq_choosable n, ← egf_choosable_eq T E hT0 hT hE0 hE, coeff_egf]
  have hfn : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp
