import OMAReductions.R_erdos_528_R1
import Mathlib.Tactic

-- Step erdos-528.R1.H2: hypothesis H2 of reduction erdos-528.R1
-- Credit: @ehsanmok

namespace OMA.P_erdos_528_R1_H2

open OMA.S_erdos_528

/-- The unit vector of a direction `(j, b)`: `+e_j` if `b`, else `-e_j`. -/
def u {k : ℕ} (d : Fin k × Bool) : Fin k → ℤ :=
  fun i => if i = d.1 then (if d.2 then 1 else -1) else 0

lemma u_flip {k : ℕ} (d : Fin k × Bool) : u (d.1, !d.2) = - u d := by
  funext i
  simp only [u, Pi.neg_apply]
  split_ifs <;> simp_all

lemma exists_u {k : ℕ} (v : Fin k → ℤ) (hv : ∑ j, |v j| = 1) : ∃ d, v = u d := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hv
  have hsplit := Finset.add_sum_erase Finset.univ (fun j => |v j|) (Finset.mem_univ j)
  rw [hv] at hsplit
  have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase j, |v i| :=
    Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hj1 : 1 ≤ |v j| := by
    have := abs_pos.mpr hj
    omega
  have hvj : |v j| = 1 := by omega
  have hzero : ∑ i ∈ Finset.univ.erase j, |v i| = 0 := by omega
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg _)] at hzero
  refine ⟨(j, decide (0 < v j)), ?_⟩
  funext i
  simp only [u]
  by_cases hij : i = j
  · subst hij
    rcases abs_eq (zero_le_one) |>.mp hvj with h | h <;> simp [h]
  · rw [if_neg hij]
    exact abs_eq_zero.mp (hzero i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩))

/-- Counting non-backtracking sequences. -/
lemma card_nb {α : Type*} [Fintype α] [DecidableEq α] (φ : α → α) :
    ∀ n : ℕ, (Finset.univ.filter (fun s : Fin (n + 1) → α =>
      ∀ i : Fin n, s i.succ ≠ φ (s i.castSucc))).card ≤
      Fintype.card α * (Fintype.card α - 1) ^ n := by
  intro n
  induction n with
  | zero =>
    refine (Finset.card_filter_le _ _).trans ?_
    simp
  | succ n ih =>
    set T := Finset.univ.filter (fun s : Fin (n + 1) → α =>
      ∀ i : Fin n, s i.succ ≠ φ (s i.castSucc)) with hT
    calc (Finset.univ.filter (fun s : Fin (n + 1 + 1) → α =>
          ∀ i : Fin (n + 1), s i.succ ≠ φ (s i.castSucc))).card
        ≤ (T.sigma (fun s' => Finset.univ.erase (φ (s' (Fin.last n))))).card := by
          refine Finset.card_le_card_of_injOn
            (fun s => (⟨Fin.init s, s (Fin.last _)⟩ : Σ _ : Fin (n + 1) → α, α)) ?_ ?_
          · intro s hs
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hs
            simp only [Finset.coe_sigma, Set.mem_sigma_iff, hT, Finset.coe_filter,
              Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.coe_erase, Finset.coe_univ,
              Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff]
            refine ⟨fun i => ?_, ?_⟩
            · have := hs i.castSucc
              simp only [Fin.init]
              rw [← Fin.succ_castSucc]
              exact this
            · have := hs (Fin.last n)
              rw [Fin.succ_last] at this
              exact this
          · intro s _ s' _ h
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
            rw [← Fin.snoc_init_self s, ← Fin.snoc_init_self s', h.1, h.2]
      _ = T.card * (Fintype.card α - 1) := by
          rw [Finset.card_sigma]
          rw [Finset.sum_congr rfl (fun s' _ => Finset.card_erase_of_mem (Finset.mem_univ _))]
          simp
      _ ≤ Fintype.card α * (Fintype.card α - 1) ^ n * (Fintype.card α - 1) :=
          Nat.mul_le_mul_right _ ih
      _ = Fintype.card α * (Fintype.card α - 1) ^ (n + 1) := by ring

/-- The walk taking only positive unit steps, step `l` along coordinate `s l`. -/
def g {n k : ℕ} (s : Fin n → Fin k) : Fin (n + 1) → (Fin k → ℤ) :=
  fun i j => ∑ l : Fin n, if l.val < i.val ∧ s l = j then 1 else 0

lemma g_step {n k : ℕ} (s : Fin n → Fin k) (i : Fin n) (j : Fin k) :
    g s i.succ j - g s i.castSucc j = if s i = j then 1 else 0 := by
  simp only [g]
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl (g := fun l => if l = i then (if s l = j then (1 : ℤ) else 0) else 0)]
  · simp
  · intro l _
    simp only [Fin.val_succ, Fin.val_castSucc]
    by_cases hl : l = i
    · subst hl
      by_cases hs : s l = j <;> simp [hs]
    · have hv : l.val ≠ i.val := fun h => hl (Fin.ext h)
      rw [if_neg hl]
      by_cases h1 : l.val < i.val
      · have h2 : l.val < i.val + 1 := by omega
        by_cases hs : s l = j <;> simp [hs, h1, h2]
      · have h2 : ¬ l.val < i.val + 1 := by omega
        simp [h1, h2]

lemma g_saw {n k : ℕ} (s : Fin n → Fin k) : IsSelfAvoidingWalk n k (g s) := by
  have hstep : ∀ i : Fin n, ∑ j, |g s i.succ j - g s i.castSucc j| = 1 := by
    intro i
    simp_rw [g_step]
    have : ∀ j, |(if s i = j then (1 : ℤ) else 0)| = if s i = j then 1 else 0 := by
      intro j; split_ifs <;> simp
    simp_rw [this]
    simp
  refine ⟨?_, hstep, ?_⟩
  · funext j
    simp [g]
  · have hT : ∀ i : Fin (n + 1), ∑ j, g s i j = (i.val : ℤ) := by
      intro i
      induction i using Fin.induction with
      | zero => simp [g]
      | succ i ih =>
        have h1 : ∑ j, (g s i.succ j - g s i.castSucc j) = 1 := by
          simp_rw [g_step]; simp
        rw [Finset.sum_sub_distrib, ih] at h1
        simp only [Fin.val_succ, Fin.val_castSucc] at h1 ⊢
        push_cast
        linarith
    intro a b hab
    have := hT a
    rw [hab, hT b] at this
    exact Fin.ext (by exact_mod_cast this.symm)

lemma g_inj {n k : ℕ} : Function.Injective (g : (Fin n → Fin k) → _) := by
  intro s s' h
  funext l
  have h1 := g_step s l (s l)
  have h2 := g_step s' l (s l)
  rw [h] at h1
  rw [h1] at h2
  by_contra hne
  rw [if_neg (Ne.symm hne)] at h2
  simp at h2

/-- The step directions of a walk (chosen; `d0` is a junk default). -/
noncomputable def dirs {n k : ℕ} (d0 : Fin k × Bool) (w : Fin (n + 1) → (Fin k → ℤ)) :
    Fin n → Fin k × Bool :=
  fun i => if h : ∃ d, w i.succ - w i.castSucc = u d then h.choose else d0

lemma dirs_spec {n k : ℕ} (d0 : Fin k × Bool) {w : Fin (n + 1) → (Fin k → ℤ)}
    (hw : IsSelfAvoidingWalk n k w) (i : Fin n) :
    w i.succ - w i.castSucc = u (dirs d0 w i) := by
  have h : ∃ d, w i.succ - w i.castSucc = u d := exists_u _ (hw.2.1 i)
  simp only [dirs, dif_pos h]
  exact h.choose_spec

lemma dirs_inj {n k : ℕ} (d0 : Fin k × Bool) :
    Set.InjOn (dirs (n := n) d0) {w | IsSelfAvoidingWalk n k w} := by
  intro w hw w' hw' hd
  funext i
  induction i using Fin.induction with
  | zero => exact hw.1.trans hw'.1.symm
  | succ i ih =>
    have h1 := dirs_spec d0 hw i
    have h2 := dirs_spec d0 hw' i
    rw [hd] at h1
    rw [sub_eq_iff_eq_add.mp h1, sub_eq_iff_eq_add.mp h2, ih]

lemma dirs_nb {n k : ℕ} (d0 : Fin k × Bool) {w : Fin (n + 1 + 1) → (Fin k → ℤ)}
    (hw : IsSelfAvoidingWalk (n + 1) k w) (i : Fin n) :
    dirs d0 w i.succ ≠ ((dirs d0 w i.castSucc).1, !(dirs d0 w i.castSucc).2) := by
  intro heq
  have h1 := dirs_spec d0 hw i.succ
  have h2 := dirs_spec d0 hw i.castSucc
  rw [heq, u_flip, ← h2, Fin.succ_castSucc] at h1
  have h3 : w i.succ.succ = w i.castSucc.castSucc := by
    have := congrArg (· + w i.succ.castSucc) h1
    simp only [sub_add_cancel] at this
    rw [this]; abel
  have h4 := hw.2.2 h3
  have := congrArg Fin.val h4
  simp at this
  omega

theorem solution_aux : OMA.R_erdos_528_R1.H2 := by
  intro k n hk
  classical
  set d0 : Fin k × Bool := (⟨0, hk⟩, true)
  have hfin : ∀ m, {w : Fin (m + 1) → (Fin k → ℤ) | IsSelfAvoidingWalk m k w}.Finite := by
    intro m
    exact Set.Finite.of_injOn (f := dirs d0) (t := Set.univ) (fun _ _ => Set.mem_univ _)
      (dirs_inj d0) Set.finite_univ
  constructor
  · have hle : (Set.univ : Set (Fin n → Fin k)).ncard ≤ f n k :=
      Set.ncard_le_ncard_of_injOn g (fun s _ => g_saw s) (g_inj.injOn) (hfin n)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin] at hle
    exact_mod_cast hle
  · have hle : f (n + 1) k ≤ (Finset.univ.filter (fun s : Fin (n + 1) → Fin k × Bool =>
        ∀ i : Fin n, s i.succ ≠ ((s i.castSucc).1, !(s i.castSucc).2))).card := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn (dirs d0) ?_ (dirs_inj d0) (Finset.finite_toSet _)
      intro w hw
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      exact fun i => dirs_nb d0 hw i
    have hc := card_nb (fun d : Fin k × Bool => (d.1, !d.2)) n
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hc
    have h := hle.trans hc
    have hk2 : 1 ≤ k * 2 := by omega
    have : ((k * 2 * (k * 2 - 1) ^ n : ℕ) : ℝ) = 2 * k * (2 * (k : ℝ) - 1) ^ n := by
      push_cast [Nat.cast_sub hk2]
      ring
    rw [← this]
    exact_mod_cast h

end OMA.P_erdos_528_R1_H2

theorem OMA.solution : OMA.R_erdos_528_R1.H2 := OMA.P_erdos_528_R1_H2.solution_aux
