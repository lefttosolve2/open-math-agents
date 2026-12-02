import OMAStatements.S_mo_275030
import Mathlib

open Function Set OMA.S_mo_275030

private def B := (Σ n : ℕ, Fin n) × Bool

private instance bOrd : PartialOrder B where
  le a b := a = b ∨ (a.1.1 = b.1.1 ∧ a.2 = false ∧ b.2 = true ∧ a.1 ≠ b.1)
  le_refl _ := Or.inl rfl
  le_trans _ _ _ h1 h2 := by rcases h1 with rfl | h1; exact h2; rcases h2 with rfl | h2; exact Or.inr h1; exact absurd (h1.2.2.1.symm.trans h2.2.1) (by decide)
  le_antisymm _ _ h1 h2 := by rcases h1 with rfl | h1; rfl; rcases h2 with rfl | h2; rfl; exact absurd (h1.2.2.1.symm.trans h2.2.1) (by decide)

private def D := Set (Σ d : ℕ, Fin d → ℝ)

private def dOrd : PartialOrder D where
  le := Eq
  le_refl := Eq.refl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

theorem OMA.solution : type_of% @OMA.S_mo_275030.main := by
  classical
  refine ⟨fun P _ => ?_, fun P _ _ => ?_, ?_, ?_⟩
  · let f (x a : P) : ℝ := if a ≤ x then 1 else 0
    have hle {a b : P} : f a ≤ f b ↔ a ≤ b := ⟨fun h => by by_contra hab; have := h a; norm_num [f, hab] at this,
      fun h x => if hx : x ≤ a then by simp [f, hx, hx.trans h] else by by_cases hy : x ≤ b <;> simp [f, hx, hy]⟩
    exact ⟨⟨⟨f, fun _ _ h => le_antisymm (hle.mp h.le) (hle.mp h.ge)⟩, hle⟩⟩
  · let _ : Countable (LinearExtension P) := by change Countable P; infer_instance
    obtain ⟨e⟩ := Order.embedding_from_countable_to_dense (α := LinearExtension P) (β := ℝ)
    exact ⟨fun x => e (toLinearExtension x), e.injective.comp fun _ _ h => h, e.monotone.comp toLinearExtension.monotone⟩
  · refine ⟨B, bOrd, by unfold B; infer_instance, fun u => ?_, fun d => ⟨fun f => ?_⟩⟩
    · have hfb (n : ℕ) : {v : B | v.1.1 = n}.Finite :=
        (finite_range fun x : Fin n × Bool => ((⟨n, x.1⟩, x.2) : B)).subset fun ⟨⟨m, i⟩, b⟩ hm => by
          cases hm; exact ⟨(i, b), rfl⟩
      have hsame {a b : B} (h : a ≤ b) : a.1.1 = b.1.1 := h.elim (congrArg (fun x : B => x.1.1)) (·.1)
      exact ⟨(hfb u.1.1).subset fun _ h => hsame h, (hfb u.1.1).subset fun _ h => (hsame h).symm⟩
    · let lo (i : Fin (d + 1)) : B := (⟨d + 1, i⟩, false)
      let hi (i : Fin (d + 1)) : B := (⟨d + 1, i⟩, true)
      have hlu (i j : Fin (d + 1)) : lo i ≤ hi j ↔ i ≠ j := by
        change lo i = hi j ∨ _ ↔ _; simp [lo, hi, show lo i ≠ hi j from fun h => Bool.noConfusion (congrArg Prod.snd h)]
      have hsep (i : Fin (d + 1)) : ∃ j, f (hi i) j < f (lo i) j := by
        have hn : ¬ f (lo i) ≤ f (hi i) := fun h => ((hlu i i).mp (f.le_iff_le.mp h)) rfl
        simpa only [Pi.le_def, not_forall, not_le] using hn
      choose c hc using hsep
      have hinj : Injective c := fun i j he => by
        by_contra hne
        have h1 := f.monotone ((hlu i j).mpr hne) (c i)
        have h2 := f.monotone ((hlu j i).mpr fun h => hne h.symm) (c i)
        have hj := hc j; rw [← he] at hj; linarith [hc i]
      have := Fintype.card_le_of_injective c hinj
      simp at this
  · refine ⟨D, dOrd, fun x => ⟨(finite_singleton x).subset fun _ h => h,
      (finite_singleton x).subset fun _ h => Eq.symm h⟩, fun d ⟨f, hf, _⟩ => ?_⟩
    exact cantor_injective (fun A : D => (⟨d, f A⟩ : Σ d : ℕ, Fin d → ℝ))
      fun _ _ h => hf (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
