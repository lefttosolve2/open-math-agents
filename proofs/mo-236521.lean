-- Upstream: statements/mo-236521.lean (declaration OMA.S_mo_236521.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_236521
import Mathlib

namespace OMA.S_mo_236521

theorem sb_key {T Ω Θ : Type} {m : ℕ} (S : Submodule ℝ (T → Ω → ℝ))
    (γ : Θ → Fin m → ℝ) (B : T → Ω → Fin m → ℝ) (φ : T → Θ → ℝ) (L : T → Θ → Ω → ℝ)
    (hL : ∀ t θ ω, L t θ ω = Real.exp ((∑ j : Fin m, γ θ j * B t ω j) + φ t θ))
    (hlog : ∀ θ, (fun t ω => Real.log (L t θ ω)) ∈ S) (hφ : ∀ θ, (fun t (_ : Ω) => φ t θ) ∈ S)
    (θ : Θ) : (fun t ω => ∑ j : Fin m, γ θ j * B t ω j) ∈ S := by
  have e : (fun t ω => ∑ j : Fin m, γ θ j * B t ω j) =
      (fun t ω => Real.log (L t θ ω)) - (fun t (_ : Ω) => φ t θ) := by
    funext t ω; simp [hL, Real.log_exp]
  rw [e]; exact S.sub_mem (hlog θ) (hφ θ)

theorem sb_span {T Ω : Type} {m : ℕ} (S : Submodule ℝ (T → Ω → ℝ)) (B : T → Ω → Fin m → ℝ)
    (s : Set (Fin m → ℝ)) (hs : ∀ x ∈ s, (fun t ω => ∑ j : Fin m, x j * B t ω j) ∈ S)
    (x : Fin m → ℝ) (hx : x ∈ Submodule.span ℝ s) : (fun t ω => ∑ j : Fin m, x j * B t ω j) ∈ S := by
  induction hx using Submodule.span_induction with
  | mem x h => exact hs x h
  | zero =>
    have e : (fun t ω => ∑ j : Fin m, (0 : Fin m → ℝ) j * B t ω j) = 0 := by funext t ω; simp
    rw [e]; exact S.zero_mem
  | add x y _ _ hx hy =>
    have e : (fun t ω => ∑ j : Fin m, (x + y) j * B t ω j) =
        (fun t ω => ∑ j : Fin m, x j * B t ω j) + (fun t ω => ∑ j : Fin m, y j * B t ω j) := by
      funext t ω; simp [add_mul, Finset.sum_add_distrib]
    rw [e]; exact S.add_mem hx hy
  | smul a x _ hx =>
    have e : (fun t ω => ∑ j : Fin m, (a • x) j * B t ω j) =
        a • (fun t ω => ∑ j : Fin m, x j * B t ω j) := by
      funext t ω; simp [Finset.mul_sum, mul_assoc]
    rw [e]; exact S.smul_mem a hx

theorem sb_rep {m k : ℕ} (c : Fin k → ℝ) (v : Fin k → Fin m → ℝ) (b : Fin m → ℝ) :
    ∑ j : Fin m, (∑ i : Fin k, c i • v i) j * b j = ∑ i : Fin k, c i * ∑ j : Fin m, v i j * b j := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem sb_main :     (∀ {T Ω Θ : Type} {m : ℕ} (S : Submodule ℝ (T → Ω → ℝ))
      (γ : Θ → Fin m → ℝ) (B : T → Ω → Fin m → ℝ) (φ : T → Θ → ℝ)
      (L : T → Θ → Ω → ℝ),
      (∀ t θ ω, L t θ ω = Real.exp ((∑ j : Fin m, γ θ j * B t ω j) + φ t θ)) →
      (∀ θ, (fun t ω => Real.log (L t θ ω)) ∈ S) →
      (∀ θ, (fun t (_ : Ω) => φ t θ) ∈ S) →
      ∃ (k : ℕ) (_ : k ≤ m) (γ' : Θ → Fin k → ℝ) (B' : T → Ω → Fin k → ℝ),
        (∀ t θ ω, L t θ ω = Real.exp ((∑ i : Fin k, γ' θ i * B' t ω i) + φ t θ)) ∧
        (∀ i : Fin k, (fun t ω => B' t ω i) ∈ S) ∧
        Submodule.span ℝ (Set.range γ') = ⊤) ∧
    (∀ {T Ω Θ : Type} {m : ℕ} (S : Submodule ℝ (T → Ω → ℝ))
      (γ : Θ → Fin m → ℝ) (B : T → Ω → Fin m → ℝ) (φ : T → Θ → ℝ)
      (L : T → Θ → Ω → ℝ),
      (∀ t θ ω, L t θ ω = Real.exp ((∑ j : Fin m, γ θ j * B t ω j) + φ t θ)) →
      (∀ θ, (fun t ω => Real.log (L t θ ω)) ∈ S) →
      (∀ θ, (fun t (_ : Ω) => φ t θ) ∈ S) →
      Submodule.span ℝ (Set.range γ) = ⊤ →
      ∀ j : Fin m, (fun t ω => B t ω j) ∈ S) ∧
    (∀ {T Ω Θ : Type} {m k : ℕ} (S : Submodule ℝ (T → Ω → ℝ))
      (γ : T → Θ → Fin m → ℝ) (B : T → Ω → Fin m → ℝ) (φ : T → Θ → ℝ)
      (L : T → Θ → Ω → ℝ) (θ₀ : Fin k → Θ),
      (∀ t θ ω, L t θ ω = Real.exp ((∑ j : Fin m, γ t θ j * B t ω j) + φ t θ)) →
      (∀ θ, (fun t ω => Real.log (L t θ ω)) ∈ S) →
      (∀ θ, (fun t (_ : Ω) => φ t θ) ∈ S) →
      (∀ t θ, γ t θ ∈ Submodule.span ℝ (Set.range (fun i : Fin k => γ t (θ₀ i)))) →
      ∃ (γ' : T → Θ → Fin k → ℝ) (B' : T → Ω → Fin k → ℝ),
        (∀ t θ ω, L t θ ω = Real.exp ((∑ i : Fin k, γ' t θ i * B' t ω i) + φ t θ)) ∧
        (∀ i : Fin k, (fun t ω => B' t ω i) ∈ S)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T Ω Θ m S γ B φ L hL hlog hφ
    obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent ℝ (Set.range γ)
    have hli' : LinearIndependent ℝ (fun x : b => (x : Fin m → ℝ)) := hli
    have : Finite b := hli'.finite
    let e := Finite.equivFin b
    have hmem : ∀ i, ((e.symm i : b) : Fin m → ℝ) ∈ Set.range γ := fun i => hbs (e.symm i).2
    choose θ₀ hθ₀ using hmem
    set v : Fin (Nat.card b) → Fin m → ℝ := fun i => γ (θ₀ i) with hvdef
    have hv : LinearIndependent ℝ v := by
      have : v = (fun x : b => (x : Fin m → ℝ)) ∘ e.symm := by funext i; exact hθ₀ i
      rw [this]; exact hli'.comp _ e.symm.injective
    have hrv : Set.range v = b := by
      ext x; constructor
      · rintro ⟨i, rfl⟩; rw [hvdef]; simp only; rw [hθ₀ i]; exact (e.symm i).2
      · intro hx; refine ⟨e ⟨x, hx⟩, ?_⟩; simp only [hvdef]; rw [hθ₀, Equiv.symm_apply_apply]
    have hin : ∀ θ, γ θ ∈ Submodule.span ℝ (Set.range v) := by
      intro θ; rw [hrv, hspan]; exact Submodule.subset_span ⟨θ, rfl⟩
    let bs := Module.Basis.span hv
    refine ⟨Nat.card b, ?_, fun θ i => bs.repr ⟨γ θ, hin θ⟩ i,
      fun t ω i => ∑ j : Fin m, v i j * B t ω j, ?_, ?_, ?_⟩
    · have h3 := hv.fintype_card_le_finrank
      simp only [Fintype.card_eq_nat_card] at h3
      simpa using h3
    · intro t θ ω
      have hs := congrArg Subtype.val (bs.sum_repr ⟨γ θ, hin θ⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, bs, Module.Basis.span_apply] at hs
      have h2 := sb_rep (fun i => bs.repr ⟨γ θ, hin θ⟩ i) v (B t ω)
      rw [hs] at h2
      rw [hL, h2]
    · intro i; exact sb_key S γ B φ L hL hlog hφ (θ₀ i)
    · rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin (Nat.card b))).span_eq]
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      refine ⟨θ₀ i, ?_⟩
      have h1 : (⟨γ (θ₀ i), hin (θ₀ i)⟩ : Submodule.span ℝ (Set.range v)) = bs i := by
        apply Subtype.ext; rw [Module.Basis.span_apply]
      rw [Pi.basisFun_apply]
      beta_reduce
      rw [h1, Module.Basis.repr_self]
      exact Finsupp.single_eq_pi_single i 1
  · intro T Ω Θ m S γ B φ L hL hlog hφ htop j
    have h := sb_span S B (Set.range γ) (by rintro _ ⟨θ, rfl⟩; exact sb_key S γ B φ L hL hlog hφ θ)
      (Pi.single j 1) (by rw [htop]; trivial)
    have e : (fun t ω => ∑ j' : Fin m, (Pi.single j (1 : ℝ) : Fin m → ℝ) j' * B t ω j') =
        (fun t ω => B t ω j) := by
      funext t ω; simp [Pi.single_apply]
    rwa [e] at h
  · intro T Ω Θ m k S γ B φ L θ₀ hL hlog hφ hspan
    choose c hc using fun t θ => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hspan t θ)
    refine ⟨c, fun t ω i => ∑ j : Fin m, γ t (θ₀ i) j * B t ω j, ?_, ?_⟩
    · intro t θ ω
      have h2 := sb_rep (c t θ) (fun i => γ t (θ₀ i)) (B t ω)
      rw [hc t θ] at h2
      rw [hL, h2]
    · intro i
      have e : (fun t ω => ∑ j : Fin m, γ t (θ₀ i) j * B t ω j) =
          (fun t ω => Real.log (L t (θ₀ i) ω)) - (fun t (_ : Ω) => φ t (θ₀ i)) := by
        funext t ω; simp [hL, Real.log_exp]
      rw [e]; exact S.sub_mem (hlog _) (hφ _)

end OMA.S_mo_236521

theorem OMA.solution : type_of% @OMA.S_mo_236521.main := OMA.S_mo_236521.sb_main
