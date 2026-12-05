import OMAStatements.S_mo_14253
open OMA.S_mo_14253
namespace OMAAux_S_mo_14253

theorem main_aux : ¬ (∃ g3 : MonoidAlgebra ℝ M, ∀ r : MonoidAlgebra ℝ M, ∃ a b c d : ℝ,
    r = a • (1 : MonoidAlgebra ℝ M) + b • MonoidAlgebra.of ℝ M g1 +
      c • MonoidAlgebra.of ℝ M g2 + d • g3) := by
  rintro ⟨g3, h⟩
  let a : Function.End ℕ := fun n => if n % 2 = 0 then n + 1 else n - 1
  let b : Function.End ℕ := fun n => if n % 2 = 0 then n else n + 1
  have ha : a * a = 1 := by
    funext n
    show a (a n) = n
    simp only [a]
    split_ifs <;> omega
  have hb : b * b = b := by
    funext n
    show b (b n) = b n
    simp only [b]
    split_ifs <;> omega
  let f : Fin 2 → Function.End ℕ := ![a, b]
  have hf : ∀ x y, rels x y → FreeMonoid.lift f x = FreeMonoid.lift f y := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [map_mul, map_one, FreeMonoid.lift_eval_of]; exact ha
    · rw [map_mul, FreeMonoid.lift_eval_of]; exact hb
  let φ : M →* Function.End ℕ := PresentedMonoid.lift f hf
  have h1 : φ g1 = a := PresentedMonoid.lift_of f hf
  have h2 : φ g2 = b := PresentedMonoid.lift_of f hf
  have hpow : ∀ n : ℕ, φ ((g2 * g1) ^ n) 0 = 2 * n := by
    intro n
    rw [map_pow, map_mul, h1, h2]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ']
      show b (a (((b * a) ^ n) 0)) = 2 * (n+1)
      rw [ih]
      have e1 : a (2 * n) = 2 * n + 1 := by
        show (if (2*n) % 2 = 0 then 2*n+1 else 2*n-1) = 2*n+1
        rw [if_pos (by omega)]
      rw [e1]
      show (if (2*n+1) % 2 = 0 then 2*n+1 else 2*n+1+1) = 2*(n+1)
      rw [if_neg (by omega)]
      omega
  have hinj : Function.Injective (fun n : ℕ => (g2 * g1) ^ n) := by
    intro m n hmn
    have h3 : φ ((g2 * g1) ^ m) 0 = φ ((g2 * g1) ^ n) 0 := congrArg (fun z => φ z 0) hmn
    rw [hpow, hpow] at h3
    omega
  have htop : Submodule.span ℝ ({1, MonoidAlgebra.of ℝ M g1, MonoidAlgebra.of ℝ M g2, g3} : Set (MonoidAlgebra ℝ M)) = ⊤ := by
    rw [eq_top_iff]
    intro r _
    obtain ⟨p, q, s, t, hr⟩ := h r
    rw [hr]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have : Module.Finite ℝ (MonoidAlgebra ℝ M) := ⟨by rw [← htop]; exact Submodule.fg_span (Set.toFinite _)⟩
  have hli := (MonoidAlgebra.basis M ℝ).linearIndependent.comp _ hinj
  have := hli.finite
  exact not_finite ℕ
end OMAAux_S_mo_14253

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_14253.main) := by exact @OMAAux_S_mo_14253.main_aux
