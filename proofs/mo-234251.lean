import OMAStatements.S_mo_234251
import Mathlib

-- Credit: @Oceanswave

open OMA.S_mo_234251

theorem OMA.solution : type_of% @OMA.S_mo_234251.main := by
  intro V
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * V)
  let denom : ℝ := 4 * ((n + 1 : ℕ) : ℝ)
  have hden_pos : (0 : ℝ) < denom := by
    dsimp only [denom]
    positivity
  let a : Fin n → ℝ := fun k => ((k.val + 1 : ℕ) : ℝ) / denom
  let b : Fin n → ℝ := fun k => 1 - a k
  have ha_pos : ∀ k : Fin n, 0 < a k := fun k => by
    dsimp only [a]
    positivity
  have ha_lt : ∀ k : Fin n, a k < 1 / 4 := fun k => by
    dsimp only [a, denom]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    have hk : ((k.val + 1 : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_lt_succ k.isLt
    linarith
  have hb_gt : ∀ k : Fin n, 3 / 4 < b k := fun k => by
    dsimp only [b]
    linarith [ha_lt k]
  have hb_lt : ∀ k : Fin n, b k < 1 := fun k => by
    dsimp only [b]
    linarith [ha_pos k]
  have ha_inj : Function.Injective a := fun j k h => by
    dsimp only [a] at h
    have h1 : ((j.val + 1 : ℕ) : ℝ) = ((k.val + 1 : ℕ) : ℝ) :=
      (div_left_inj' hden_pos.ne').mp h
    have h2 : j.val + 1 = k.val + 1 := by exact_mod_cast h1
    exact Fin.ext (Nat.succ.inj h2)
  let U : Set ℝ := ⋃ k : Fin n, ({a k, b k} : Set ℝ)
  let A : Fin (n + 1) → Set ℝ :=
    Fin.lastCases (Set.Icc (0 : ℝ) 1 \ U) (fun k => ({a k, b k} : Set ℝ))
  have hA_last : A (Fin.last n) = Set.Icc (0 : ℝ) 1 \ U := by
    dsimp only [A]; rw [Fin.lastCases_last]
  have hA_cast : ∀ k : Fin n, A (Fin.castSucc k) = {a k, b k} := fun k => by
    dsimp only [A]; rw [Fin.lastCases_castSucc]
  have h0U : (0 : ℝ) ∉ U := by
    intro h
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with hk | hk
    · linarith [ha_pos k]
    · linarith [hb_gt k]
  have h1U : (1 : ℝ) ∉ U := by
    intro h
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with hk | hk
    · linarith [ha_lt k]
    · linarith [hb_lt k]
  refine ⟨n + 1, A, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [hA_last]
      exact ⟨0, ⟨⟨le_rfl, zero_le_one⟩, h0U⟩⟩
    · rw [hA_cast]
      exact ⟨a k, Set.mem_insert (a k) {b k}⟩
  · intro i j
    refine Fin.lastCases ?_ (fun k => ?_) i
    · refine Fin.lastCases (fun h => absurd rfl h) (fun l _ => ?_) j
      dsimp only [Function.onFun]
      rw [hA_last, hA_cast]
      exact Set.disjoint_left.mpr fun x hx hxl => hx.2 (Set.mem_iUnion.mpr ⟨l, hxl⟩)
    · refine Fin.lastCases (fun _ => ?_) (fun l hkl => ?_) j
      · dsimp only [Function.onFun]
        rw [hA_cast, hA_last]
        exact Set.disjoint_left.mpr fun x hxk hx => hx.2 (Set.mem_iUnion.mpr ⟨k, hxk⟩)
      · dsimp only [Function.onFun]
        rw [hA_cast, hA_cast]
        have hne : k ≠ l := fun h => hkl (congrArg Fin.castSucc h)
        refine Set.disjoint_left.mpr fun x hxk hxl => ?_
        rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hxk hxl
        rcases hxk with rfl | rfl <;> rcases hxl with hxl | hxl
        · exact hne (ha_inj hxl)
        · linarith [ha_lt k, hb_gt l]
        · linarith [hb_gt k, ha_lt l]
        · dsimp only [b] at hxl
          exact hne (ha_inj (by linarith))
  · apply Set.Subset.antisymm
    · refine Set.iUnion_subset fun i => Fin.lastCases ?_ (fun k => ?_) i
      · rw [hA_last]
        exact Set.sdiff_subset
      · rw [hA_cast]
        intro x hx
        rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact ⟨(ha_pos k).le, by linarith [ha_lt k]⟩
        · exact ⟨by linarith [hb_gt k], (hb_lt k).le⟩
    · intro x hx
      by_cases hxU : x ∈ U
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hxU
        exact Set.mem_iUnion.mpr ⟨Fin.castSucc k, by rw [hA_cast]; exact hk⟩
      · exact Set.mem_iUnion.mpr ⟨Fin.last n, by rw [hA_last]; exact ⟨hx, hxU⟩⟩
  · have hterm : ∀ i : Fin (n + 1), (1 / 2 : ℝ) ≤ sSup (A i) - sInf (A i) := by
      intro i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · rw [hA_last]
        have hsup : sSup (Set.Icc (0 : ℝ) 1 \ U) = 1 :=
          IsGreatest.csSup_eq ⟨⟨⟨zero_le_one, le_rfl⟩, h1U⟩, fun x hx => hx.1.2⟩
        have hinf : sInf (Set.Icc (0 : ℝ) 1 \ U) = 0 :=
          IsLeast.csInf_eq ⟨⟨⟨le_rfl, zero_le_one⟩, h0U⟩, fun x hx => hx.1.1⟩
        rw [hsup, hinf]
        norm_num
      · rw [hA_cast]
        have hab : a k ≤ b k := by linarith [ha_lt k, hb_gt k]
        have hsup : sSup ({a k, b k} : Set ℝ) = b k := by
          refine IsGreatest.csSup_eq ⟨Set.mem_insert_of_mem _ (Set.mem_singleton _), fun x hx => ?_⟩
          rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl
          · exact hab
          · exact le_rfl
        have hinf : sInf ({a k, b k} : Set ℝ) = a k := by
          refine IsLeast.csInf_eq ⟨Set.mem_insert _ _, fun x hx => ?_⟩
          rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl
          · exact le_rfl
          · exact hab
        rw [hsup, hinf]
        linarith [ha_lt k, hb_gt k]
    calc V < ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) := by push_cast; linarith
      _ = ∑ _i : Fin (n + 1), (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin (n + 1), (sSup (A i) - sInf (A i)) :=
          Finset.sum_le_sum fun i _ => hterm i
