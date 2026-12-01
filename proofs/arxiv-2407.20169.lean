import OMAStatements.S_arxiv_2407_20169
import Mathlib

namespace OMA.ARXIV240720169P

open Metric

def Tsum (l : List (ℝ × ℝ)) : ℝ := (l.map Prod.snd).sum

def Wsum (l : List (ℝ × ℝ)) : ℝ := (l.map (fun p => p.2 * p.1)).sum

def Sep (l : List (ℝ × ℝ)) : Prop :=
  ∃ c : ℝ, (∀ p ∈ l, p.1 + p.2 < c ∨ c < p.1 - p.2) ∧ (∃ p ∈ l, p.1 + p.2 < c) ∧
    (∃ p ∈ l, c < p.1 - p.2)

lemma Tsum_perm {l l' : List (ℝ × ℝ)} (h : l.Perm l') : Tsum l = Tsum l' :=
  (h.map _).sum_eq

lemma Wsum_perm {l l' : List (ℝ × ℝ)} (h : l.Perm l') : Wsum l = Wsum l' :=
  (h.map _).sum_eq

lemma Tsum_cons (a : ℝ × ℝ) (l : List (ℝ × ℝ)) : Tsum (a :: l) = a.2 + Tsum l := by
  simp [Tsum]

lemma Wsum_cons (a : ℝ × ℝ) (l : List (ℝ × ℝ)) : Wsum (a :: l) = a.2 * a.1 + Wsum l := by
  simp [Wsum]

lemma Tsum_nonneg (l : List (ℝ × ℝ)) (h : ∀ p ∈ l, 0 < p.2) : 0 ≤ Tsum l := by
  induction l with
  | nil => simp [Tsum]
  | cons a t ih =>
    rw [Tsum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun p hp => h p (List.mem_cons_of_mem a hp))
    linarith

lemma le_Tsum (l : List (ℝ × ℝ)) (h : ∀ p ∈ l, 0 < p.2) (p : ℝ × ℝ) (hp : p ∈ l) :
    p.2 ≤ Tsum l := by
  rw [Tsum_perm (List.perm_cons_erase hp), Tsum_cons]
  have := Tsum_nonneg (l.erase p) (fun q hq => h q (List.mem_of_mem_erase hq))
  linarith

theorem GG1 : ∀ (k : ℕ) (l : List (ℝ × ℝ)), l.length = k → (∀ p ∈ l, 0 < p.2) → ¬ Sep l →
    ∀ p ∈ l, |p.1 * Tsum l - Wsum l| ≤ (Tsum l - p.2) * Tsum l := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro l hlen hpos hns p hp
    rcases l with _ | ⟨a0, _ | ⟨b0, t0⟩⟩
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      simp [Tsum, Wsum, mul_comm]
    · -- at least two elements
      set l := a0 :: b0 :: t0 with hl
      have hne : l.toFinset.Nonempty := ⟨a0, by simp [hl]⟩
      obtain ⟨a, haF, hamin⟩ := l.toFinset.exists_min_image (fun q => q.1 - q.2) hne
      have ha : a ∈ l := List.mem_toFinset.mp haF
      have hamin' : ∀ q ∈ l, a.1 - a.2 ≤ q.1 - q.2 :=
        fun q hq => hamin q (List.mem_toFinset.mpr hq)
      have hperm1 := List.perm_cons_erase ha
      have hlen1 : (l.erase a).length + 1 = l.length := by
        rw [hperm1.length_eq]; simp
      by_cases hov : ∃ b ∈ l.erase a, b.1 - b.2 ≤ a.1 + a.2
      · obtain ⟨b, hb, hbov⟩ := hov
        have hbl : b ∈ l := List.mem_of_mem_erase hb
        have hab1 : a.1 - a.2 ≤ b.1 - b.2 := hamin' b hbl
        have hapos := hpos a ha
        have hbpos := hpos b hbl
        set rest := (l.erase a).erase b with hrest
        have hperm2 := List.perm_cons_erase hb
        have hperm : l.Perm (a :: b :: rest) := hperm1.trans (List.Perm.cons a hperm2)
        set M : ℝ × ℝ := ((a.2 * a.1 + b.2 * b.1) / (a.2 + b.2), a.2 + b.2) with hM
        have hsum0 : 0 < a.2 + b.2 := by linarith
        have hMW : M.2 * M.1 = a.2 * a.1 + b.2 * b.1 := by
          simp only [hM]
          field_simp
        have haM : |a.1 - M.1| ≤ b.2 := by
          have e : a.1 - M.1 = b.2 * (a.1 - b.1) / (a.2 + b.2) := by
            simp only [hM]; field_simp; ring
          rw [e, abs_div, abs_mul, abs_of_pos hbpos, abs_of_pos hsum0, div_le_iff₀ hsum0]
          have : |a.1 - b.1| ≤ a.2 + b.2 := by rw [abs_le]; constructor <;> linarith
          nlinarith
        have hbM : |b.1 - M.1| ≤ a.2 := by
          have e : b.1 - M.1 = a.2 * (b.1 - a.1) / (a.2 + b.2) := by
            simp only [hM]; field_simp; ring
          rw [e, abs_div, abs_mul, abs_of_pos hapos, abs_of_pos hsum0, div_le_iff₀ hsum0]
          have : |b.1 - a.1| ≤ a.2 + b.2 := by rw [abs_le]; constructor <;> linarith
          nlinarith
        set l' := M :: rest with hl'
        have hT : Tsum l' = Tsum l := by
          rw [Tsum_perm hperm, hl', Tsum_cons, Tsum_cons, Tsum_cons]
          simp only [hM]
          ring
        have hW : Wsum l' = Wsum l := by
          rw [Wsum_perm hperm, hl', Wsum_cons, Wsum_cons, Wsum_cons, hMW]
          ring
        have hlen' : l'.length < k := by
          have h2 := hperm.length_eq
          simp only [List.length_cons] at h2
          simp only [hl', List.length_cons]
          omega
        have hpos' : ∀ q ∈ l', 0 < q.2 := by
          intro q hq
          rcases List.mem_cons.mp hq with h | h
          · rw [h]; exact hsum0
          · exact hpos q (List.mem_of_mem_erase (List.mem_of_mem_erase h))
        have hmemrest : ∀ q ∈ rest, q ∈ l := fun q hq =>
          List.mem_of_mem_erase (List.mem_of_mem_erase hq)
        have hns' : ¬ Sep l' := by
          rintro ⟨c, h1, ⟨q1, hq1, hq1l⟩, ⟨q2, hq2, hq2r⟩⟩
          apply hns
          refine ⟨c, ?_, ?_, ?_⟩
          · intro q hq
            rcases List.mem_cons.mp (hperm.mem_iff.mp hq) with h | h
            · rcases h1 M List.mem_cons_self with hM1 | hM1
              · left; rw [h]; have := abs_le.mp haM; linarith
              · right; rw [h]; have := abs_le.mp haM; linarith
            · rcases List.mem_cons.mp h with h' | h'
              · rcases h1 M List.mem_cons_self with hM1 | hM1
                · left; rw [h']; have := abs_le.mp hbM; linarith
                · right; rw [h']; have := abs_le.mp hbM; linarith
              · exact h1 q (List.mem_cons_of_mem M h')
          · rcases List.mem_cons.mp hq1 with h | h
            · refine ⟨a, ha, ?_⟩
              rw [h] at hq1l
              have := abs_le.mp haM
              linarith
            · exact ⟨q1, hmemrest q1 h, hq1l⟩
          · rcases List.mem_cons.mp hq2 with h | h
            · refine ⟨a, ha, ?_⟩
              rw [h] at hq2r
              have := abs_le.mp haM
              linarith
            · exact ⟨q2, hmemrest q2 h, hq2r⟩
        have IH := ih l'.length hlen' l' rfl hpos' hns'
        rw [hT, hW] at IH
        have hTnn : 0 ≤ Tsum l := Tsum_nonneg l hpos
        rcases List.mem_cons.mp (hperm.mem_iff.mp hp) with h | h
        · rw [h]
          have hMb := IH M List.mem_cons_self
          have e : a.1 * Tsum l - Wsum l = (a.1 - M.1) * Tsum l + (M.1 * Tsum l - Wsum l) := by ring
          rw [e]
          calc |(a.1 - M.1) * Tsum l + (M.1 * Tsum l - Wsum l)|
              ≤ |(a.1 - M.1) * Tsum l| + |M.1 * Tsum l - Wsum l| := abs_add_le _ _
            _ ≤ b.2 * Tsum l + (Tsum l - M.2) * Tsum l := by
                rw [abs_mul, abs_of_nonneg hTnn]
                gcongr
            _ = (Tsum l - a.2) * Tsum l := by simp only [hM]; ring
        · rcases List.mem_cons.mp h with h' | h'
          · rw [h']
            have hMb := IH M List.mem_cons_self
            have e : b.1 * Tsum l - Wsum l = (b.1 - M.1) * Tsum l + (M.1 * Tsum l - Wsum l) := by ring
            rw [e]
            calc |(b.1 - M.1) * Tsum l + (M.1 * Tsum l - Wsum l)|
                ≤ |(b.1 - M.1) * Tsum l| + |M.1 * Tsum l - Wsum l| := abs_add_le _ _
              _ ≤ a.2 * Tsum l + (Tsum l - M.2) * Tsum l := by
                  rw [abs_mul, abs_of_nonneg hTnn]
                  gcongr
              _ = (Tsum l - b.2) * Tsum l := by simp only [hM]; ring
          · exact IH p (List.mem_cons_of_mem M h')
      · -- no overlap: separation
        push Not at hov
        exfalso
        have hne2 : (l.erase a).toFinset.Nonempty := by
          rw [List.toFinset_nonempty_iff, ← List.length_pos_iff_ne_nil]
          have : 2 ≤ l.length := by simp [hl]
          omega
        obtain ⟨b, hbF, hbmin⟩ := (l.erase a).toFinset.exists_min_image (fun q => q.1 - q.2) hne2
        have hb : b ∈ l.erase a := List.mem_toFinset.mp hbF
        have hgap := hov b hb
        apply hns
        refine ⟨(a.1 + a.2 + (b.1 - b.2)) / 2, ?_, ⟨a, ha, by linarith⟩,
          ⟨b, List.mem_of_mem_erase hb, by linarith⟩⟩
        intro q hq
        rcases List.mem_cons.mp (hperm1.mem_iff.mp hq) with h | h
        · left; rw [h]; linarith
        · right
          have := hbmin q (List.mem_toFinset.mpr h)
          linarith

theorem solved : ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin 2)) (τ : Fin n → ℝ),
    (∀ i, 0 < τ i) →
    (¬ ∃ (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ), u ≠ 0 ∧
      (∀ i, (∀ p ∈ closedBall (x i) (τ i), inner ℝ u p < c) ∨
            (∀ p ∈ closedBall (x i) (τ i), c < inner ℝ u p)) ∧
      (∃ i, ∀ p ∈ closedBall (x i) (τ i), inner ℝ u p < c) ∧
      (∃ i, ∀ p ∈ closedBall (x i) (τ i), c < inner ℝ u p)) →
    ∃ z : EuclideanSpace ℝ (Fin 2), ∀ i, closedBall (x i) (τ i) ⊆ closedBall z (∑ j, τ j) := by
  intro n x τ hτ hns
  set T := ∑ j, τ j with hT
  set S : EuclideanSpace ℝ (Fin 2) := ∑ j, τ j • x j with hS
  set z : EuclideanSpace ℝ (Fin 2) := T⁻¹ • S with hz
  refine ⟨z, fun i => ?_⟩
  have hTpos : 0 < T := Finset.sum_pos (fun j _ => hτ j) ⟨i, Finset.mem_univ i⟩
  have hTi : τ i ≤ T := Finset.single_le_sum (fun j _ => (hτ j).le) (Finset.mem_univ i)
  have hTz : T • z = S := by
    rw [hz, smul_smul, mul_inv_cancel₀ hTpos.ne', one_smul]
  -- upper and lower interval bounds for points of a disk
  have hup : ∀ (u : EuclideanSpace ℝ (Fin 2)), ‖u‖ = 1 → ∀ j, ∀ p ∈ closedBall (x j) (τ j),
      inner ℝ u p ≤ inner ℝ u (x j) + τ j := by
    intro u hu j p hp
    have h1 : inner ℝ u p = inner ℝ u (x j) + inner ℝ u (p - x j) := by
      rw [inner_sub_right]; ring
    have h2 : inner ℝ u (p - x j) ≤ ‖u‖ * ‖p - x j‖ := real_inner_le_norm _ _
    have h3 : ‖p - x j‖ ≤ τ j := by rw [← dist_eq_norm]; exact mem_closedBall.mp hp
    rw [hu, one_mul] at h2
    linarith
  have hlo : ∀ (u : EuclideanSpace ℝ (Fin 2)), ‖u‖ = 1 → ∀ j, ∀ p ∈ closedBall (x j) (τ j),
      inner ℝ u (x j) - τ j ≤ inner ℝ u p := by
    intro u hu j p hp
    have h1 : inner ℝ u p = inner ℝ u (x j) + inner ℝ u (p - x j) := by
      rw [inner_sub_right]; ring
    have h2 : |inner ℝ u (p - x j)| ≤ ‖u‖ * ‖p - x j‖ := abs_real_inner_le_norm _ _
    have h3 : ‖p - x j‖ ≤ τ j := by rw [← dist_eq_norm]; exact mem_closedBall.mp hp
    rw [hu, one_mul] at h2
    have := neg_abs_le (inner ℝ u (p - x j))
    linarith
  have key : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 → inner ℝ u (x i - z) ≤ T - τ i := by
    intro u hu
    set l : List (ℝ × ℝ) := List.ofFn (fun j => (inner ℝ u (x j), τ j)) with hl
    have hTl : Tsum l = T := by
      simp only [Tsum, hl, List.map_ofFn, Function.comp_def, List.sum_ofFn]
      exact hT.symm
    have hWl : Wsum l = T * inner ℝ u z := by
      simp only [Wsum, hl, List.map_ofFn, Function.comp_def, List.sum_ofFn]
      have e : inner ℝ u S = ∑ j, τ j * inner ℝ u (x j) := by
        rw [hS, inner_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [real_inner_smul_right]
      rw [← e, ← hTz, real_inner_smul_right]
    have hpos : ∀ p ∈ l, 0 < p.2 := by
      intro p hp
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
      exact hτ j
    have hnsep : ¬ Sep l := by
      rintro ⟨c, h1, ⟨p, hp, hpl⟩, ⟨q, hq, hqr⟩⟩
      apply hns
      refine ⟨u, c, ?_, ?_, ?_, ?_⟩
      · intro h0
        rw [h0, norm_zero] at hu
        exact zero_ne_one hu
      · intro j
        rcases h1 (inner ℝ u (x j), τ j) (List.mem_ofFn.mpr ⟨j, rfl⟩) with h | h
        · left
          intro p hp
          have := hup u hu j p hp
          simp only at h
          linarith
        · right
          intro p hp
          have := hlo u hu j p hp
          simp only at h
          linarith
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
        refine ⟨j, fun p hp' => ?_⟩
        have := hup u hu j p hp'
        simp only at hpl
        linarith
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
        refine ⟨j, fun p hp' => ?_⟩
        have := hlo u hu j p hp'
        simp only at hqr
        linarith
    have hmem : (inner ℝ u (x i), τ i) ∈ l := List.mem_ofFn.mpr ⟨i, rfl⟩
    have h := GG1 _ l rfl hpos hnsep _ hmem
    rw [hTl, hWl] at h
    simp only at h
    have e : inner ℝ u (x i) * T - T * inner ℝ u z = (inner ℝ u (x i - z)) * T := by
      rw [inner_sub_right]; ring
    rw [e, abs_mul, abs_of_pos hTpos] at h
    have h2 := le_of_mul_le_mul_right h hTpos
    exact le_trans (le_abs_self _) h2
  have hnorm : ‖x i - z‖ ≤ T - τ i := by
    by_cases h0 : x i - z = 0
    · rw [h0, norm_zero]; linarith
    · have hnpos : 0 < ‖x i - z‖ := norm_pos_iff.mpr h0
      set u := ‖x i - z‖⁻¹ • (x i - z) with hu
      have hu1 : ‖u‖ = 1 := by
        rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnpos.ne']
      have hk := key u hu1
      have e : inner ℝ u (x i - z) = ‖x i - z‖ := by
        rw [hu, real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp
      rw [e] at hk
      exact hk
  intro p hp
  rw [mem_closedBall]
  have h1 : dist p (x i) ≤ τ i := mem_closedBall.mp hp
  have h2 : dist (x i) z ≤ T - τ i := by rw [dist_eq_norm]; exact hnorm
  calc dist p z ≤ dist p (x i) + dist (x i) z := dist_triangle _ _ _
    _ ≤ τ i + (T - τ i) := add_le_add h1 h2
    _ = T := by ring

end OMA.ARXIV240720169P

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_20169.main := OMA.ARXIV240720169P.solved
