import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1_H2_R1
-- Step Erdos723.erdos_723.variants.leq_11.R1.H2.R1.H2.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R1.H2.R2.H1.R1.H2.R1
-- Credit: @lennyRug
open Finset

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1_H2_R1.H1 := by
  classical
  intro mate R h0 hE hM hC _
  have disj : ∀ t e g, e ∈ R t → g ∈ R t → e ≠ g → Disjoint e g := by
    intro t e g he hg hne
    rw [Finset.disjoint_left]
    intro i hie hig
    apply hne
    have hi0 : i ≠ 0 := fun h => (hE t e he).2.1 (h ▸ hie)
    have him : i ≠ mate t := fun h => (hE t e he).2.2 (h ▸ hie)
    exact (hM t i hi0 him).unique ⟨he, hie⟩ ⟨hg, hig⟩
  constructor
  · intro P t u htu
    by_contra hcon
    rw [not_le, Finset.one_lt_card] at hcon
    obtain ⟨e, he, g, hg, hne⟩ := hcon
    rw [mem_inter] at he hg
    have hd := disj t e g he.1 hg.1 hne
    have := (P e g (hE t e he.1).1 (hE t g hg.1).1 (hE t e he.1).2.1 (hE t g hg.1).2.1 hd).unique
      ⟨he.1, hg.1⟩ ⟨he.2, hg.2⟩
    exact htu (this ▸ rfl)
  · intro B e f he2 hf2 he0 hf0 hd
    have key : ∀ t u, e ∈ R t → e ∈ R u → ∀ g, g ≠ e → g ∈ R t → g ∈ R u → t = u := by
      intro t u het heu g hge hgt hgu
      by_cases hm : mate t = mate u
      · exact (hC (mate t) (h0 t) e he2 he0 (hE t e het).2.2).unique ⟨rfl, het⟩ ⟨hm.symm, heu⟩
      · exfalso
        have := B t u hm
        rw [← not_lt] at this
        exact this (Finset.one_lt_card.mpr
          ⟨e, mem_inter.mpr ⟨het, heu⟩, g, mem_inter.mpr ⟨hgt, hgu⟩, hge.symm⟩)
    have hfe : f ≠ e := by
      intro h
      rw [h, disjoint_self_iff_empty] at hd
      rw [hd] at he2
      simp at he2
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hf2
    have ha0 : a ≠ 0 := fun h => hf0 (by simp [h])
    have hb0 : b ≠ 0 := fun h => hf0 (by simp [h])
    have hae : a ∉ e := fun h => Finset.disjoint_left.mp hd h (by simp)
    have hbe : b ∉ e := fun h => Finset.disjoint_left.mp hd h (by simp)
    obtain ⟨S, hS⟩ : ∃ S : Finset (Fin 12), ∀ j, j ∈ S ↔ (j ≠ 0 ∧ j ∉ e ∧ j ≠ a) :=
      ⟨univ.filter (fun j => j ≠ 0 ∧ j ∉ e ∧ j ≠ a), fun j => by simp⟩
    have step : ∀ j ∈ S, ∃ p, p ∈ S ∧ ∃ t, mate t = j ∧ e ∈ R t ∧
        ({a, p} : Finset (Fin 12)) ∈ R t := by
      intro j hj
      obtain ⟨hj0, hje, hja⟩ := (hS j).mp hj
      obtain ⟨t, ⟨ht, het⟩, -⟩ := hC j hj0 e he2 he0 hje
      obtain ⟨g, ⟨hg, hag⟩, -⟩ := hM t a ha0 (by rw [ht]; exact hja.symm)
      have hg2 := (hE t g hg).1
      have hg0 := (hE t g hg).2.1
      have hge : g ≠ e := fun h => hae (h ▸ hag)
      have hdg := disj t g e hg het hge
      obtain ⟨p, hpa, rfl⟩ : ∃ p, p ≠ a ∧ g = {a, p} := by
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hg2
        simp only [mem_insert, mem_singleton] at hag
        rcases hag with rfl | rfl
        · exact ⟨y, hxy.symm, rfl⟩
        · exact ⟨x, hxy, Finset.pair_comm x a⟩
      refine ⟨p, (hS p).mpr ⟨?_, ?_, hpa⟩, t, ht, het, hg⟩
      · exact fun h => hg0 (by simp [h])
      · exact fun h => Finset.disjoint_left.mp hdg (by simp) h
    choose φ hφS hφ using step
    have inj : ∀ j1 j2 (h1 : j1 ∈ S) (h2 : j2 ∈ S), φ j1 h1 = φ j2 h2 → j1 = j2 := by
      intro j1 j2 h1 h2 heq
      obtain ⟨t1, hm1, he1, hg1⟩ := hφ j1 h1
      obtain ⟨t2, hm2, he2', hg2⟩ := hφ j2 h2
      rw [heq] at hg1
      have hne : ({a, φ j2 h2} : Finset (Fin 12)) ≠ e := fun h => hae (h ▸ by simp)
      have := key t1 t2 he1 he2' _ hne hg1 hg2
      rw [← hm1, ← hm2, this]
    have hbS : b ∈ S := (hS b).mpr ⟨hb0, hbe, hab.symm⟩
    obtain ⟨j, hj, hbj⟩ := Finset.surj_on_of_inj_on_of_card_le φ hφS inj le_rfl b hbS
    obtain ⟨t, -, het, hgt⟩ := hφ j hj
    rw [← hbj] at hgt
    exact ⟨t, ⟨het, hgt⟩, fun u hu => key u t hu.1 het _ hfe hu.2 hgt⟩
