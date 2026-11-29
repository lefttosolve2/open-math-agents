import OMAStatements.S_arxiv_2602_02642
import Mathlib


open OMA.S_arxiv_2602_02642

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_02642.main := by
  intro n M σ h
  classical
  rcases h with ⟨s, j, hsne, himg, hneq, hM, hinj⟩
  let f : Fin n → Fin n := fun i => if i ∈ s then j i else σ i
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha : a ∈ s
    · by_cases hb : b ∈ s
      · have hja : j a = j b := by
          have hfa : f a = j a := by simp [f, ha]
          have hfb : f b = j b := by simp [f, hb]
          rw [hfa, hfb] at hab
          exact hab
        exact hinj ha hb hja
      · have hfa : f a = j a := by simp [f, ha]
        have hfb : f b = σ b := by simp [f, hb]
        have hab' : j a = σ b := by
          rw [hfa, hfb] at hab
          exact hab
        have hja_mem : j a ∈ s.image j := Finset.mem_image.mpr ⟨a, ha, rfl⟩
        have hja_mem' : j a ∈ s.image (σ : Fin n → Fin n) := by
          simpa [himg] using hja_mem
        rcases Finset.mem_image.mp hja_mem' with ⟨c, hc, hc_eq⟩
        have hbc : b = c := by
          apply σ.injective
          rw [← hab', hc_eq]
        have hb_s : b ∈ s := by simpa [hbc] using hc
        exfalso
        exact hb hb_s
    · by_cases hb : b ∈ s
      · have hfa : f a = σ a := by simp [f, ha]
        have hfb : f b = j b := by simp [f, hb]
        have hab' : σ a = j b := by
          rw [hfa, hfb] at hab
          exact hab
        have hjb_mem : j b ∈ s.image j := Finset.mem_image.mpr ⟨b, hb, rfl⟩
        have hjb_mem' : j b ∈ s.image (σ : Fin n → Fin n) := by
          simpa [himg] using hjb_mem
        rcases Finset.mem_image.mp hjb_mem' with ⟨c, hc, hc_eq⟩
        have hac : a = c := by
          apply σ.injective
          rw [hab', hc_eq]
        have ha_s : a ∈ s := by simpa [hac] using hc
        exfalso
        exact ha ha_s
      · have hfa : f a = σ a := by simp [f, ha]
        have hfb : f b = σ b := by simp [f, hb]
        have hab' : σ a = σ b := by
          rw [hfa, hfb] at hab
          exact hab
        exact σ.injective hab'
  have hf_surj : Function.Surjective f := by
    intro y
    rcases σ.surjective y with ⟨a, haeq⟩
    by_cases ha : a ∈ s
    · have hy : y ∈ s.image (σ : Fin n → Fin n) := by
        rw [← haeq]
        exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
      have hy' : y ∈ s.image j := by
        simpa [himg] using hy
      rcases Finset.mem_image.mp hy' with ⟨b, hb, hbj⟩
      refine ⟨b, ?_⟩
      have hfb : f b = j b := by simp [f, hb]
      rw [hfb, hbj]
    · refine ⟨a, ?_⟩
      have hfa : f a = σ a := by simp [f, ha]
      rw [hfa, haeq]
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine ⟨τ, ?_, ?_⟩
  · rcases hsne with ⟨i, hi⟩
    intro hτ
    have hτi : τ i = j i := by
      change f i = j i
      simp [f, hi]
    have h_eq : τ i = σ i := by rw [hτ]
    rw [hτi] at h_eq
    exact hneq i hi h_eq
  · unfold selectedSum
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ s
    · have hτi : τ i = j i := by
        change f i = j i
        simp [f, hi]
      rw [hτi]
      exact hM i hi
    · have hτi : τ i = σ i := by
        change f i = σ i
        simp [f, hi]
      rw [hτi]
