import OMAStatements.S_mo_426750

namespace OMA.Disp
open OMA.S_mo_426750

def emb (n : ℕ) (s : Fin n) : Fin (1 + 1) ↪ Fin n × Fin 2 :=
  ⟨fun i => (s, i), fun a b h => by simpa using h⟩

def K (n : ℕ) : Complex 1 (Fin n × Fin 2) (Fin n) where
  vertices := emb n
  distinct := by
    intro s t h
    have : (s, (0 : Fin 2)) ∈ Set.range (emb n t) := by
      have h' : Set.range (emb n s) = Set.range (emb n t) := h
      rw [← h']; exact ⟨0, rfl⟩
    obtain ⟨i, hi⟩ := this
    exact (congrArg Prod.fst hi).symm

lemma val_eq (n : ℕ) (s : Fin n) (x : Fin n × Fin 2 → ℝ) (hx : (K n).InFace s x)
    (hs : ∑ v, x v = 1) : ∑ v, ((v.1 : ℕ) : ℝ) * x v = ((s : ℕ) : ℝ) := by
  have : ∀ v : Fin n × Fin 2, ((v.1 : ℕ) : ℝ) * x v = ((s : ℕ) : ℝ) * x v := by
    intro v
    by_cases h : v.1 = s
    · rw [h]
    · have : x v = 0 := hx v (by
        rintro ⟨i, hi⟩
        apply h
        rw [← hi]; rfl)
      simp [this]
  rw [Finset.sum_congr rfl (fun v _ => this v), ← Finset.mul_sum, hs, mul_one]

lemma not_overlap (n : ℕ) (δ : ℝ) (hn : 1 < δ * n) : ¬ (K n).HasOverlap δ := by
  intro H
  unfold Complex.HasOverlap at H
  let F : C((K n).Realization, Fin 1 → ℝ) :=
    ⟨fun x _ => ∑ v, ((v.1 : ℕ) : ℝ) * x.val v, by
      apply continuous_pi; intro _
      apply continuous_iff_continuousAt.2
      intro x
      obtain ⟨s, hs⟩ := x.2.2.2
      have : ∃ v, 0 < x.val v := by
        by_contra hc
        push Not at hc
        have h0 : ∑ v, x.val v = 0 :=
          Finset.sum_eq_zero (fun v _ => le_antisymm (hc v) (x.2.1 v))
        have := x.2.2.1
        rw [h0] at this; exact zero_ne_one this
      obtain ⟨v, hv⟩ := this
      have hvs : v.1 = s := by
        by_contra hne
        have := hs v (by
          rintro ⟨i, hi⟩
          apply hne
          rw [← hi]; rfl)
        linarith
      have hU : IsOpen {z : (K n).Realization | 0 < z.val v} :=
        isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)
      apply (continuousAt_const (y := ((s : ℕ) : ℝ))).congr
      apply Filter.eventually_of_mem (hU.mem_nhds hv)
      intro z hz
      obtain ⟨t, ht⟩ := z.2.2.2
      have hts : t = s := by
        by_contra hne
        have := ht v (by
          rintro ⟨i, hi⟩
          apply hne
          rw [← hvs, ← hi]; rfl)
        have hz : 0 < z.val v := hz
        linarith
      subst hts
      exact (val_eq n t _ ht z.2.2.1).symm⟩
  obtain ⟨y, hy⟩ := H F
  apply absurd hy
  rw [not_le]
  refine lt_of_le_of_lt (b := 1) ?_ (by simpa using hn)
  norm_cast
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  obtain ⟨x, hxa, hx⟩ := ha
  obtain ⟨z, hzb, hz⟩ := hb
  have e1 := congrFun hx 0
  have e2 := congrFun hz 0
  simp only [F, ContinuousMap.coe_mk] at e1 e2
  rw [val_eq n a _ hxa x.2.2.1] at e1
  rw [val_eq n b _ hzb z.2.2.1] at e2
  have : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by rw [e1, e2]
  exact Fin.ext (by exact_mod_cast this)

end OMA.Disp

open OMA.S_mo_426750 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426750.main) := by
  intro h
  obtain ⟨δ, hδ, H⟩ := h 1 one_pos
  have hn : 1 < δ * ((⌈1/δ⌉₊ + 1 : ℕ) : ℝ) := by
    have h1 : 1 / δ ≤ (⌈1/δ⌉₊ : ℝ) := Nat.le_ceil _
    push_cast
    have : 1 ≤ δ * ⌈1/δ⌉₊ := by
      rw [div_le_iff₀ hδ] at h1; linarith
    nlinarith
  apply OMA.Disp.not_overlap _ δ hn
  have : Nonempty (Fin (⌈1/δ⌉₊ + 1)) := ⟨0⟩
  exact H _ _ (OMA.Disp.K _) (fun _ => 0) 0 (by
    intro f _; simp) (by simp)
