import FormalConjectures.ErdosProblems.«447»
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Finset.Sum

/-!
Erdős Problem 447(i), by the fiber-minimum argument in D. Kleitman,
On a combinatorial problem of Erdős, Proc. Amer. Math. Soc. 17 (1966), 139–141.
https://doi.org/10.1090/S0002-9939-1966-0184866-9

The central-binomial estimates below come from the formalization by @BetAdmin237.
https://github.com/lefttosolve2/open-math-agents/pull/1040
-/

open Filter Asymptotics Finset
open scoped BigOperators

namespace OMA.Erdos447Fibers

private noncomputable def fiberMinima {α : Type*} [Fintype α] [DecidableEq α]
    (P : Finset α → Prop) : Finset (Finset α) := by
  classical
  exact univ.filter fun B => P B ∧ ∀ C : Finset α, C ⊂ B → ¬ P C

private lemma mem_fiberMinima {α : Type*} [Fintype α] [DecidableEq α]
    {P : Finset α → Prop} {B : Finset α} :
    B ∈ fiberMinima P ↔ P B ∧ ∀ C : Finset α, C ⊂ B → ¬ P C := by
  classical
  simp [fiberMinima]

private lemma card_fiberMinima {α : Type*} [Fintype α] [DecidableEq α]
    (P : Finset α → Prop) :
    (fiberMinima P).card ≤ (Fintype.card α).choose (Fintype.card α / 2) := by
  apply IsAntichain.sperner
  intro A hA B hB hne hsub
  exact (mem_fiberMinima.mp hB).2 A (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    (mem_fiberMinima.mp hA).1

private lemma card_fiberImages_le {ι α β : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] [DecidableEq β] (P : ι → Finset α → Prop)
    (join : ι → Finset α → β) :
    ((univ : Finset ι).biUnion fun i => (fiberMinima (P i)).image (join i)).card ≤
      Fintype.card ι * (Fintype.card α).choose (Fintype.card α / 2) := by
  calc
    _ ≤ ∑ i : ι, ((fiberMinima (P i)).image (join i)).card := card_biUnion_le
    _ ≤ ∑ _i : ι, (Fintype.card α).choose (Fintype.card α / 2) :=
      sum_le_sum fun i _ => card_image_le.trans (card_fiberMinima (P i))
    _ = _ := by simp

private lemma card_family_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (F : Finset (Finset (α ⊕ β))) (hF : F.UnionFree) :
    F.card ≤ 2 ^ Fintype.card α * (Fintype.card β).choose (Fintype.card β / 2) +
      2 ^ Fintype.card β * (Fintype.card α).choose (Fintype.card α / 2) := by
  classical
  let rows := (univ : Finset (Finset α)).biUnion fun A =>
    (fiberMinima fun B : Finset β => A.disjSum B ∈ F).image (A.disjSum ·)
  let cols := (univ : Finset (Finset β)).biUnion fun B =>
    (fiberMinima fun A : Finset α => A.disjSum B ∈ F).image (·.disjSum B)
  have cover : F ⊆ rows ∪ cols := by
    intro S hS
    let A := S.toLeft
    let B := S.toRight
    have recover : A.disjSum B = S := toLeft_disjSum_toRight
    have hAB : A.disjSum B ∈ F := recover.symm ▸ hS
    -- A strict predecessor in each fiber would give two distinct sets with union S.
    by_cases hRow : ∀ D : Finset β, D ⊂ B → A.disjSum D ∉ F
    · apply mem_union_left cols
      exact mem_biUnion.mpr ⟨A, mem_univ _,
        mem_image.mpr ⟨B, mem_fiberMinima.mpr ⟨hAB, hRow⟩, recover⟩⟩
    · push Not at hRow
      obtain ⟨D, hDB, hD⟩ := hRow
      have hCol : ∀ C : Finset α, C ⊂ A → C.disjSum B ∉ F := by
        intro C hCA hC
        have hUnion : A.disjSum D ∪ C.disjSum B = A.disjSum B := by
          ext (x | x)
          · simp only [mem_union, inl_mem_disjSum]
            exact or_iff_left_of_imp (fun hx => hCA.le hx)
          · simp only [mem_union, inr_mem_disjSum]
            exact or_iff_right_of_imp (fun hx => hDB.le hx)
        refine hF hD hC hAB ?_ ?_ ?_ hUnion
        · exact fun h => (ne_of_lt hCA).symm (disjSum_inj.mp h).1
        · exact fun h => (ne_of_lt hCA) (disjSum_inj.mp h).1
        · exact fun h => (ne_of_lt hDB) (disjSum_inj.mp h).2
      apply mem_union_right rows
      exact mem_biUnion.mpr ⟨B, mem_univ _,
        mem_image.mpr ⟨A, mem_fiberMinima.mpr ⟨hAB, hCol⟩, recover⟩⟩
  have hrows : rows.card ≤ 2 ^ Fintype.card α *
      (Fintype.card β).choose (Fintype.card β / 2) := by
    simpa only [rows, Fintype.card_finset] using
      card_fiberImages_le (fun (A : Finset α) (B : Finset β) => A.disjSum B ∈ F) Finset.disjSum
  have hcols : cols.card ≤ 2 ^ Fintype.card β *
      (Fintype.card α).choose (Fintype.card α / 2) := by
    simpa only [cols, Fintype.card_finset] using
      card_fiberImages_le (fun (B : Finset β) (A : Finset α) => A.disjSum B ∈ F)
        (fun B A => A.disjSum B)
  exact (card_le_card cover).trans ((card_union_le rows cols).trans (Nat.add_le_add hrows hcols))

private lemma maxUnionFree_le (a b : ℕ) :
    Erdos447.maxUnionFree (a + b) ≤ 2 ^ a * b.choose (b / 2) + 2 ^ b * a.choose (a / 2) := by
  unfold Erdos447.maxUnionFree
  have hne : ({k | ∃ F : Finset (Finset (Fin (a + b))), F.UnionFree ∧ F.card = k} : Set ℕ).Nonempty := by
    refine ⟨0, ∅, ?_, rfl⟩
    unfold Finset.UnionFree Set.Triplewise
    intro x hx
    simp at hx
  apply csSup_le hne
  rintro k ⟨F, hF, rfl⟩
  let relabel : Fin (a + b) ↪ Fin a ⊕ Fin b := finSumFinEquiv.symm.toEmbedding
  let mapSet : Finset (Fin (a + b)) ↪ Finset (Fin a ⊕ Fin b) :=
    ⟨Finset.map relabel, Finset.map_injective relabel⟩
  have hMap : (F.map mapSet).UnionFree := by
    intro A hA B hB C hC hAB hBC hAC hUnion
    obtain ⟨X, hX, rfl⟩ := mem_map.mp hA
    obtain ⟨Y, hY, rfl⟩ := mem_map.mp hB
    obtain ⟨Z, hZ, rfl⟩ := mem_map.mp hC
    apply hF hX hY hZ (fun h => hAB (congrArg mapSet h))
      (fun h => hBC (congrArg mapSet h)) (fun h => hAC (congrArg mapSet h))
    apply mapSet.injective
    change (X ∪ Y).map relabel = Z.map relabel
    change X.map relabel ∪ Y.map relabel = Z.map relabel at hUnion
    simpa only [Finset.map_union] using hUnion
  simpa only [Finset.card_map, Fintype.card_fin] using card_family_le (F.map mapSet) hMap

private theorem cb_sq (m : ℕ) : (Nat.centralBinom m) ^ 2 * (2 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    have h1 : 4 * (2 * m + 1) * (2 * m + 3) ≤ 16 * (m + 1) ^ 2 := by nlinarith
    have key : ((m + 1) * Nat.centralBinom (m + 1)) ^ 2 * (2 * (m + 1) + 1) ≤
        (m + 1) ^ 2 * 16 ^ (m + 1) := by
      rw [h]
      calc (2 * (2 * m + 1) * Nat.centralBinom m) ^ 2 * (2 * (m + 1) + 1)
          = 4 * (2 * m + 1) * (2 * m + 3) * ((Nat.centralBinom m) ^ 2 * (2 * m + 1)) := by ring
        _ ≤ 16 * (m + 1) ^ 2 * 16 ^ m := Nat.mul_le_mul h1 ih
        _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by ring
    have h2 : (m + 1) ^ 2 * ((Nat.centralBinom (m + 1)) ^ 2 * (2 * (m + 1) + 1)) ≤
        (m + 1) ^ 2 * 16 ^ (m + 1) := by
      calc _ = ((m + 1) * Nat.centralBinom (m + 1)) ^ 2 * (2 * (m + 1) + 1) := by ring
        _ ≤ _ := key
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)

private theorem choose_sq (n : ℕ) : (n.choose (n / 2)) ^ 2 * (n + 1) ≤ 4 ^ n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : 2 * m / 2 = m := by omega
    rw [hm, ← Nat.centralBinom_eq_two_mul_choose]
    have := cb_sq m
    calc _ ≤ 16 ^ m := this
      _ = 4 ^ (2 * m) := by rw [pow_mul]; norm_num
  · have hm : (2 * m + 1) / 2 = m := by omega
    rw [hm]
    have hc : Nat.centralBinom (m + 1) = 2 * (2 * m + 1).choose m := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      have e : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
      rw [e, Nat.choose_succ_succ, Nat.choose_symm_half]
      ring
    have := cb_sq (m + 1)
    rw [hc] at this
    have h4 : 4 * (((2 * m + 1).choose m) ^ 2 * (2 * m + 1 + 1)) ≤ 4 * 4 ^ (2 * m + 1) := by
      calc 4 * (((2 * m + 1).choose m) ^ 2 * (2 * m + 1 + 1))
          ≤ (2 * (2 * m + 1).choose m) ^ 2 * (2 * (m + 1) + 1) := by ring_nf; omega
        _ ≤ 16 ^ (m + 1) := this
        _ = 4 * 4 ^ (2 * m + 1) := by rw [pow_succ, pow_succ, pow_mul]; norm_num; ring
    omega

private theorem choose_isLittleO :
    (fun n : ℕ => (n.choose (n / 2) : ℝ)) =o[atTop] (fun n : ℕ => (2 : ℝ) ^ n) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / c ^ 2)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hQ : ((n.choose (n / 2) : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast choose_sq n
  have hc2 : 0 < c ^ 2 := by positivity
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 < c ^ 2 * ((n : ℝ) + 1) := by
    rw [div_lt_iff₀ hc2] at hN
    nlinarith
  have h4 : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  by_contra hlt
  push Not at hlt
  have hpos : 0 ≤ c * (2 : ℝ) ^ n := by positivity
  have hsq : (c * (2 : ℝ) ^ n) ^ 2 < ((n.choose (n / 2) : ℕ) : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hlt hpos two_ne_zero
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2pos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ 2 := by positivity
  have := mul_lt_mul_of_pos_right hsq hn0
  nlinarith [mul_lt_mul_of_pos_right h1 h2pos]

theorem littleO :
    (fun n : ℕ => (Erdos447.maxUnionFree n : ℝ)) =o[atTop] (fun n : ℕ => (2 : ℝ) ^ n) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hSmall : ∀ᶠ k : ℕ in atTop,
      ‖(k.choose (k / 2) : ℝ)‖ ≤ (ε / 2) * ‖(2 : ℝ) ^ k‖ :=
    Asymptotics.isLittleO_iff.mp choose_isLittleO (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hSmall
  have choose_le (k : ℕ) (hk : N ≤ k) :
      (k.choose (k / 2) : ℝ) ≤ (ε / 2) * (2 : ℝ) ^ k := by
    have h := hN k hk
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (k.choose (k / 2) : ℝ)),
      Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ k)] at h
    exact h
  filter_upwards [eventually_ge_atTop (2 * N)] with n hn
  let a := n / 2
  let b := n - a
  have ha : N ≤ a := by dsimp [a]; omega
  have hb : N ≤ b := by dsimp [a, b]; omega
  have hsplit : a + b = n := Nat.add_sub_of_le (Nat.div_le_self n 2)
  have hcount := maxUnionFree_le a b
  rw [hsplit] at hcount
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc
    (Erdos447.maxUnionFree n : ℝ) ≤
        (2 : ℝ) ^ a * (b.choose (b / 2) : ℝ) + (2 : ℝ) ^ b * (a.choose (a / 2) : ℝ) := by
      exact_mod_cast hcount
    _ ≤ (2 : ℝ) ^ a * ((ε / 2) * (2 : ℝ) ^ b) +
        (2 : ℝ) ^ b * ((ε / 2) * (2 : ℝ) ^ a) :=
      add_le_add (mul_le_mul_of_nonneg_left (choose_le b hb) (by positivity))
        (mul_le_mul_of_nonneg_left (choose_le a ha) (by positivity))
    _ = ε * (2 : ℝ) ^ n := by
      rw [← hsplit, pow_add]
      ring

end OMA.Erdos447Fibers

theorem OMA.solution : type_of% @Erdos447.erdos_447.parts.i :=
  OMA.Erdos447Fibers.littleO
