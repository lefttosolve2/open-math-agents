import OMAStatements.S_opg_growth_of_finitely_presented_groups

/-!
Adyan's question reduces to finding a finitely presented, non-virtually-nilpotent
group with a single subexponential word-growth estimate. Gromov's polynomial
growth theorem rules out polynomial bounds, and a uniform word-length
comparison transfers the subexponential estimate to every finite generating set.
-/
-- Credit: @para1lel

namespace OMA.R_opg_growth_of_finitely_presented_groups_R1

open OMA.S_opg_growth_of_finitely_presented_groups
open scoped Pointwise

section WordBalls

variable {G : Type*} [Group G]

private theorem ball_mono {S : Set G} {m n : ℕ} (h : m ≤ n) :
    ball S m ⊆ ball S n := by
  rintro g ⟨l, hl, hw, hp⟩
  exact ⟨l, hl.trans h, hw, hp⟩

private theorem ball_mul_mem {S : Set G} {m n : ℕ} {x y : G}
    (hx : x ∈ ball S m) (hy : y ∈ ball S n) : x * y ∈ ball S (m + n) := by
  obtain ⟨a, ha, hwa, rfl⟩ := hx
  obtain ⟨b, hb, hwb, rfl⟩ := hy
  refine ⟨a ++ b, ?_, ?_, List.prod_append⟩
  · simpa only [List.length_append] using Nat.add_le_add ha hb
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hwa z hz
    · exact hwb z hz

private theorem ball_inv_mem {S : Set G} {n : ℕ} {x : G} (hx : x ∈ ball S n) :
    x⁻¹ ∈ ball S n := by
  obtain ⟨l, hl, hw, rfl⟩ := hx
  refine ⟨(l.map fun y => y⁻¹).reverse, by simpa using hl, ?_, (List.prod_inv_reverse l).symm⟩
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hz)
  simpa only [inv_inv, or_comm] using hw y hy

private theorem ball_finite {S : Set G} (hS : S.Finite) (n : ℕ) : (ball S n).Finite := by
  let A := {x : G | x ∈ S ∨ x⁻¹ ∈ S}
  have hA : A.Finite := hS.union (Set.Finite.preimage (fun _ _ _ _ h => inv_injective h) hS)
  induction n with
  | zero =>
      apply (Set.finite_singleton (1 : G)).subset
      rintro g ⟨l, hl, _, hp⟩
      have he : l = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
      simpa [he] using hp.symm
  | succ n ih =>
      apply ((Set.finite_singleton (1 : G)).union (hA.mul ih)).subset
      rintro g ⟨l, hl, hw, hp⟩
      cases l with
      | nil => exact Or.inl (by simpa using hp.symm)
      | cons x l =>
          apply Or.inr
          exact Set.mem_mul.mpr ⟨x, hw x (by simp), l.prod,
            ⟨l, Nat.le_of_succ_le_succ hl, fun z hz => hw z (List.mem_cons_of_mem _ hz), rfl⟩, hp⟩

private theorem exists_radius_of_closure {S : Set G} (hS : Subgroup.closure S = ⊤) (x : G) :
    ∃ n, x ∈ ball S n := by
  have hx : x ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
      refine ⟨1, [y], by simp, ?_, by simp⟩
      intro z hz
      simpa only [List.mem_singleton.mp hz] using Or.inl hy
  | one => exact ⟨0, [], by simp, by simp, by simp⟩
  | mul y z _ _ hy hz =>
      obtain ⟨i, hi⟩ := hy
      obtain ⟨j, hj⟩ := hz
      exact ⟨i + j, ball_mul_mem hi hj⟩
  | inv y _ hy =>
      obtain ⟨i, hi⟩ := hy
      exact ⟨i, ball_inv_mem hi⟩

private theorem uniform_radius {S T : Set G} (hS : Subgroup.closure S = ⊤) (hT : T.Finite) :
    ∃ k : ℕ, 0 < k ∧ ∀ x ∈ T, x ∈ ball S k := by
  classical
  choose radius hradius using exists_radius_of_closure hS
  let k := hT.toFinset.sup radius + 1
  refine ⟨k, Nat.zero_lt_succ _, ?_⟩
  intro x hx
  have h : radius x ≤ hT.toFinset.sup radius := Finset.le_sup (f := radius) (by simpa using hx)
  exact ball_mono (h.trans (Nat.le_succ _)) (hradius x)

private theorem ball_comparison {S T : Set G} {k : ℕ}
    (h : ∀ x ∈ T, x ∈ ball S k) (n : ℕ) : ball T n ⊆ ball S (k * n) := by
  rintro g ⟨l, hl, hw, rfl⟩
  have hword (w : List G) (hw : ∀ x ∈ w, x ∈ T ∨ x⁻¹ ∈ T) :
      w.prod ∈ ball S (k * w.length) := by
    induction w with
    | nil => exact ⟨[], by simp, by simp, by simp⟩
    | cons x w ih =>
        have hx : x ∈ ball S k := by
          rcases hw x (by simp) with hx | hx
          · exact h x hx
          · simpa only [inv_inv] using ball_inv_mem (h x⁻¹ hx)
        have ht := ih (fun z hz => hw z (List.mem_cons_of_mem _ hz))
        simpa only [List.length_cons, Nat.mul_succ, List.prod_cons, Nat.add_comm] using
          ball_mul_mem hx ht
  exact ball_mono (Nat.mul_le_mul_left k hl) (hword l hw)

private theorem subexponential_of_generators {S T : Set G}
    (hS : S.Finite) (hSc : Subgroup.closure S = ⊤) (hT : T.Finite)
    (hgrowth : IsSubexponential (growth S)) : IsSubexponential (growth T) := by
  obtain ⟨k, hk, hr⟩ := uniform_radius hSc hT
  intro c hc
  let a : ℝ := c ^ ((k : ℝ)⁻¹)
  have hk_real : 0 < (k : ℝ) := by exact_mod_cast hk
  have ha : 1 < a := Real.one_lt_rpow hc (inv_pos.mpr hk_real)
  have hapow : a ^ k = c := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ c),
      inv_mul_cancel₀ hk_real.ne', Real.rpow_one]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hgrowth a ha)
  apply Filter.eventually_atTop.mpr
  refine ⟨N, fun n hn => ?_⟩
  have hrad : n ≤ k * n := by
    have hk_one : 1 ≤ k := Nat.succ_le_of_lt hk
    simpa only [one_mul] using Nat.mul_le_mul_right n hk_one
  have hle : growth T n ≤ growth S (k * n) :=
    Set.ncard_le_ncard (ball_comparison hr n) (ball_finite hS (k * n))
  calc
    (growth T n : ℝ) ≤ (growth S (k * n) : ℝ) := by exact_mod_cast hle
    _ ≤ a ^ (k * n) := hN _ (hn.trans hrad)
    _ = c ^ n := by rw [pow_mul, hapow]

end WordBalls

/-- A finitely presented non-virtually-nilpotent group with a subexponential bound
for a chosen finite generating set. -/
def H1 : Prop :=
  ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧
    ¬ Group.IsVirtuallyNilpotent G ∧
    ∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤ ∧ IsSubexponential (growth S)

/-- The polynomial-to-virtually-nilpotent implication of Gromov's theorem, stated
with bounds on the word balls of the chosen generating set. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (T : Set G), T.Finite → Subgroup.closure T = ⊤ →
    IsPolynomiallyBounded (growth T) → Group.IsVirtuallyNilpotent G

theorem main : H1 → H2 → type_of% @OMA.S_opg_growth_of_finitely_presented_groups.main := by
  intro construction gromov
  obtain ⟨G, inst, hfp, hnn, S, hS, hSc, hgrowth⟩ := construction
  let _ : Group G := inst
  refine ⟨G, inst, hfp, fun T hT hTc => ⟨?_, ?_⟩⟩
  · exact subexponential_of_generators hS hSc hT hgrowth
  · exact fun hpoly => hnn (gromov G T hT hTc hpoly)

end OMA.R_opg_growth_of_finitely_presented_groups_R1
