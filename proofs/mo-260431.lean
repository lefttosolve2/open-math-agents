import OMAStatements.S_mo_260431
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_260431.main := by
  refine ⟨⟨{0, 1 / 2, 1}, ?_, ?_, ?_⟩, ?_⟩
  · exact Finset.card_eq_three.2 ⟨0, 1 / 2, 1, by norm_num, by norm_num, by norm_num, rfl⟩
  · intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> constructor <;> norm_num
  · intro Q hQ
    have hP : ∀ x : ℝ, x ∈ ((({0, 1 / 2, 1} : Finset ℝ)) : Set ℝ) →
        x = 0 ∨ x = 1 / 2 ∨ x = 1 := by
      intro x hx
      simpa only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] using hx
    have h01 : ∀ x : ℝ, x ∈ ((({0, 1 / 2, 1} : Finset ℝ)) : Set ℝ) → x ∈ Set.Icc (0 : ℝ) 1 := by
      intro x hx
      rcases hP x hx with rfl | rfl | rfl <;> constructor <;> norm_num
    by_cases hb : (1 / 2 : ℝ) ∈ Q
    · refine ⟨{z | z ∈ Set.Icc (0 : ℝ) 1 ∧ (z = 0 → (0 : ℝ) ∈ Q) ∧ (z = 1 → (1 : ℝ) ∈ Q)},
        ⟨fun z hz => hz.1, Or.inl ⟨?_⟩⟩, ?_⟩
      · intro x hx y hy z hz
        refine ⟨⟨hx.1.1.trans hz.1, hz.2.trans hy.1.2⟩, fun e => hx.2.1 ?_, fun e => hy.2.2 ?_⟩
        · exact le_antisymm (e ▸ hz.1) hx.1.1
        · exact le_antisymm hy.1.2 (e ▸ hz.2)
      · ext z
        constructor
        · rintro ⟨⟨_, h0, h1⟩, hzP⟩
          rcases hP z hzP with rfl | rfl | rfl
          · exact h0 rfl
          · exact hb
          · exact h1 rfl
        · intro hz
          exact ⟨⟨h01 z (hQ hz), fun e => e ▸ hz, fun e => e ▸ hz⟩, hQ hz⟩
    · refine ⟨Q, ⟨fun z hz => h01 z (hQ hz), Or.inr ⟨?_⟩⟩, Set.inter_eq_left.2 hQ⟩
      intro x hx y hy z hz
      refine ⟨⟨hx.1.1.trans hz.1, hz.2.trans hy.1.2⟩, fun hzQ => ?_⟩
      rcases hP z (hQ hzQ) with e | e | e
      · have : x = 0 := le_antisymm (e ▸ hz.1) hx.1.1
        exact hx.2 (this ▸ e ▸ hzQ)
      · exact hb (e ▸ hzQ)
      · have : y = 1 := le_antisymm hy.1.2 (e ▸ hz.2)
        exact hy.2 (this ▸ e ▸ hzQ)
  · intro P hcard hP01 hS
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hbc, hcd⟩ : ∃ a b c d : ℝ,
        a ∈ (P : Set ℝ) ∧ b ∈ (P : Set ℝ) ∧ c ∈ (P : Set ℝ) ∧ d ∈ (P : Set ℝ) ∧
        a < b ∧ b < c ∧ c < d :=
      ⟨P.orderEmbOfFin rfl ⟨0, by omega⟩, P.orderEmbOfFin rfl ⟨1, by omega⟩,
        P.orderEmbOfFin rfl ⟨2, by omega⟩, P.orderEmbOfFin rfl ⟨3, by omega⟩,
        Finset.mem_coe.2 (P.orderEmbOfFin_mem rfl _), Finset.mem_coe.2 (P.orderEmbOfFin_mem rfl _),
        Finset.mem_coe.2 (P.orderEmbOfFin_mem rfl _), Finset.mem_coe.2 (P.orderEmbOfFin_mem rfl _),
        (P.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 (by norm_num)),
        (P.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 (by norm_num)),
        (P.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 (by norm_num))⟩
    obtain ⟨s, ⟨hs01, hs⟩, hsP⟩ := hS {a, c} (by
      intro x hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hc)
    have has : a ∈ s := by
      have : a ∈ s ∩ (P : Set ℝ) := by rw [hsP]; exact Set.mem_insert _ _
      exact this.1
    have hcs : c ∈ s := by
      have : c ∈ s ∩ (P : Set ℝ) := by rw [hsP]; exact Set.mem_insert_of_mem _ rfl
      exact this.1
    have hbs : b ∉ s := by
      intro h
      have : b ∈ s ∩ (P : Set ℝ) := ⟨h, hb⟩
      rw [hsP] at this
      rcases this with e | e
      · exact hab.ne' e
      · exact hbc.ne e
    have hds : d ∉ s := by
      intro h
      have : d ∈ s ∩ (P : Set ℝ) := ⟨h, hd⟩
      rw [hsP] at this
      rcases this with e | e
      · exact (hab.trans (hbc.trans hcd)).ne' e
      · exact hcd.ne' e
    rcases hs with h | h
    · exact hbs (h.out has hcs ⟨hab.le, hbc.le⟩)
    · exact (h.out ⟨hP01 hb, hbs⟩ ⟨hP01 hd, hds⟩ ⟨hbc.le, hcd.le⟩).2 hcs
