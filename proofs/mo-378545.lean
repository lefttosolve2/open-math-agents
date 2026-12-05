import OMAStatements.S_mo_378545
import Mathlib

open OMA.S_mo_378545

namespace L2aux

def qEquiv {w e : ℕ} (H : OMA.S_mo_378545.Graph w e) (s : Finset (Fin e)) (k : ℕ) :
    {c : Fin w → Fin k // ∀ i ∈ s, c (H.left i) = c (H.right i)} ≃
      (Quot (joined H s) → Fin k) where
  toFun c := Quot.lift c.1 (by
    rintro a b ⟨i, hi, rfl, rfl⟩
    exact c.2 i hi)
  invFun g := ⟨fun a => g (Quot.mk _ a), fun i hi => congrArg g (Quot.sound ⟨i, hi, rfl, rfl⟩)⟩
  left_inv c := Subtype.ext rfl
  right_inv g := by
    funext q
    induction q using Quot.ind
    rfl

theorem card_const {w e : ℕ} (H : OMA.S_mo_378545.Graph w e) (s : Finset (Fin e)) (k : ℕ) :
    (Finset.univ.filter fun c : Fin w → Fin k => ∀ i ∈ s, c (H.left i) = c (H.right i)).card
      = k ^ components H s := by
  have h1 : (Finset.univ.filter fun c : Fin w → Fin k =>
      ∀ i ∈ s, c (H.left i) = c (H.right i)).card
      = Nat.card {c : Fin w → Fin k // ∀ i ∈ s, c (H.left i) = c (H.right i)} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [h1, Nat.card_congr (qEquiv H s k), Nat.card_fun, Nat.card_fin]
  rfl

theorem whitney {w e : ℕ} (H : OMA.S_mo_378545.Graph w e) (k : ℕ) : (properCount H k : ℤ) =
      ∑ s : Finset (Fin e), (-1 : ℤ)^s.card * (k : ℤ)^(components H s) := by
  have h2 : ∀ s : Finset (Fin e), (-1 : ℤ)^s.card * (k : ℤ)^(components H s) =
      ∑ c : Fin w → Fin k,
        if s ⊆ Finset.univ.filter (fun i => c (H.left i) = c (H.right i))
          then (-1 : ℤ)^s.card else 0 := by
    intro s
    have hc := card_const H s k
    have hf : (Finset.univ.filter fun c : Fin w → Fin k =>
        s ⊆ Finset.univ.filter (fun i => c (H.left i) = c (H.right i))) =
        Finset.univ.filter fun c : Fin w → Fin k => ∀ i ∈ s, c (H.left i) = c (H.right i) := by
      ext c; simp [Finset.subset_iff]
    rw [← Finset.sum_filter, Finset.sum_const, hf, nsmul_eq_mul, hc]
    push_cast
    ring
  simp_rw [h2]
  rw [Finset.sum_comm]
  have h3 : ∀ c : Fin w → Fin k,
      (∑ s : Finset (Fin e),
        if s ⊆ Finset.univ.filter (fun i => c (H.left i) = c (H.right i))
          then (-1 : ℤ)^s.card else 0) =
      if (Finset.univ.filter (fun i => c (H.left i) = c (H.right i))) = ∅ then 1 else 0 := by
    intro c
    rw [← Finset.sum_filter]
    rw [show (Finset.univ.filter fun s : Finset (Fin e) =>
        s ⊆ Finset.univ.filter (fun i => c (H.left i) = c (H.right i))) =
        (Finset.univ.filter (fun i => c (H.left i) = c (H.right i))).powerset from by
      ext s; simp]
    rw [Finset.sum_powerset_neg_one_pow_card]
  simp_rw [h3]
  rw [Finset.sum_boole]
  unfold properCount
  exact_mod_cast congrArg Finset.card (by
    ext c
    simp [Finset.filter_eq_empty_iff])

theorem dual_eq {v w u e : ℕ} (G : OMA.S_mo_378545.Graph v e) (H : OMA.S_mo_378545.Graph w e)
    (J : OMA.S_mo_378545.Graph u e)
    (hH : abstractDual G H) (hJ : abstractDual G J) (k : ℕ) :
    properCount H k = properCount J k := by
  obtain ⟨h1, h2⟩ := hH
  obtain ⟨j1, j2⟩ := hJ
  have hr : ∀ s, OMA.S_mo_378545.rank H s = OMA.S_mo_378545.rank J s := fun s => by
    rw [h2, j2]
  have hwu : (w : ℤ) = u := by
    have := hr Finset.univ
    rw [OMA.S_mo_378545.rank, OMA.S_mo_378545.rank, h1, j1] at this
    push_cast at this
    linarith
  have hc : ∀ s, components H s = components J s := by
    intro s
    have h := hr s
    rw [OMA.S_mo_378545.rank, OMA.S_mo_378545.rank] at h
    have h' : (components H s : ℤ) = components J s := by linarith
    exact_mod_cast h'
  have : (properCount H k : ℤ) = properCount J k := by
    rw [whitney, whitney]
    simp_rw [hc]
  exact_mod_cast this

end L2aux

theorem OMA.solution : type_of% @OMA.S_mo_378545.main := by
  refine ⟨fun v w u e G H J hH hJ k => L2aux.dual_eq G H J hH hJ k,
    fun w e H k => L2aux.whitney H k,
    ![1,2,4,5,6,7,3,0], ![2,6,4,5,1,7,3,0], ![0,1,0,2,2,0,0,2], ![0,1,1,2,2,1,0,2],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_378545.torusMap
    decide +kernel
  · unfold OMA.S_mo_378545.torusMap
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
