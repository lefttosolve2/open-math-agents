import OMAStatements.S_mo_236521
import Mathlib.LinearAlgebra.Dimension.Finite

namespace OMA.P_mo_236521

private lemma inner_mem_of_log_mem {T Ω Θ : Type} {m : ℕ}
    (S : Submodule ℝ (T → Ω → ℝ))
    (γ : T → Θ → Fin m → ℝ) (B : T → Ω → Fin m → ℝ) (φ : T → Θ → ℝ)
    (L : T → Θ → Ω → ℝ)
    (hL : ∀ t θ ω, L t θ ω = Real.exp ((∑ j : Fin m, γ t θ j * B t ω j) + φ t θ))
    (hlog : ∀ θ, (fun t ω => Real.log (L t θ ω)) ∈ S)
    (hφ : ∀ θ, (fun t (_ : Ω) => φ t θ) ∈ S)
    (θ : Θ) :
    (fun t ω => ∑ j : Fin m, γ t θ j * B t ω j) ∈ S := by
  have hsub : (fun t ω => Real.log (L t θ ω)) - (fun t (_ : Ω) => φ t θ) ∈ S :=
    S.sub_mem (hlog θ) (hφ θ)
  have heq :
      (fun t ω => Real.log (L t θ ω)) - (fun t (_ : Ω) => φ t θ) =
        (fun t ω => ∑ j : Fin m, γ t θ j * B t ω j) := by
    funext t ω
    simp only [Pi.sub_apply, hL t θ ω, Real.log_exp, add_sub_cancel_right]
  rwa [heq] at hsub

private lemma sum_linear_comb_inner {m k : ℕ}
    (v : Fin m → ℝ) (u : Fin k → Fin m → ℝ) (c : Fin k → ℝ) (b : Fin m → ℝ)
    (hv : ∑ i : Fin k, c i • u i = v) :
    ∑ j : Fin m, v j * b j = ∑ i : Fin k, c i * (∑ j : Fin m, u i j * b j) := by
  rw [← hv]
  calc
    ∑ j : Fin m, (∑ i : Fin k, c i • u i) j * b j
        = ∑ j : Fin m, (∑ i : Fin k, c i * u i j) * b j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    _ = ∑ j : Fin m, ∑ i : Fin k, c i * (u i j * b j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    _ = ∑ i : Fin k, ∑ j : Fin m, c i * (u i j * b j) := Finset.sum_comm
    _ = ∑ i : Fin k, c i * (∑ j : Fin m, u i j * b j) := by
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

private lemma part1 {T Ω Θ : Type} {m : ℕ} (S : Submodule ℝ (T → Ω → ℝ))
    (γ : Θ → Fin m → ℝ) (B : T → Ω → Fin m → ℝ) (φ : T → Θ → ℝ)
    (L : T → Θ → Ω → ℝ)
    (hL : ∀ t θ ω, L t θ ω = Real.exp ((∑ j : Fin m, γ θ j * B t ω j) + φ t θ))
    (hlog : ∀ θ, (fun t ω => Real.log (L t θ ω)) ∈ S)
    (hφ : ∀ θ, (fun t (_ : Ω) => φ t θ) ∈ S) :
    ∃ (k : ℕ) (_ : k ≤ m) (γ' : Θ → Fin k → ℝ) (B' : T → Ω → Fin k → ℝ),
      (∀ t θ ω, L t θ ω = Real.exp ((∑ i : Fin k, γ' θ i * B' t ω i) + φ t θ)) ∧
      (∀ i : Fin k, (fun t ω => B' t ω i) ∈ S) ∧
      Submodule.span ℝ (Set.range γ') = ⊤ := by
  let V : Submodule ℝ (Fin m → ℝ) := Submodule.span ℝ (Set.range γ)
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ (Set.range γ)
  have hV_eq : Submodule.span ℝ (Set.range (Subtype.val : s → Fin m → ℝ)) = V := by
    simpa [Subtype.range_coe] using hs_span
  let b_s : Module.Basis s ℝ V :=
    (Module.Basis.span hs_li).map (LinearEquiv.ofEq _ _ hV_eq)
  have hrank_lt : Module.rank ℝ V < Cardinal.aleph0 :=
    lt_of_le_of_lt (Submodule.rank_le V) (Module.rank_lt_aleph0 ℝ (Fin m → ℝ))
  have hfin_s : Finite s := b_s.finite_index_of_rank_lt_aleph0 hrank_lt
  let : Fintype s := Fintype.ofFinite s
  let k : ℕ := Fintype.card s
  have hk_le : k ≤ m := by
    have h1 : k ≤ Module.finrank ℝ (Fin m → ℝ) := hs_li.fintype_card_le_finrank
    have h2 : Module.finrank ℝ (Fin m → ℝ) = m := by
      simp [Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin m))]
    omega
  let e : Fin k ≃ s := (Fintype.equivFin s).symm
  let b : Module.Basis (Fin k) ℝ V := b_s.reindex e.symm
  have hb_mem : ∀ i : Fin k, ((b i : V) : Fin m → ℝ) ∈ Set.range γ := by
    intro i
    have h1 : ((b i : V) : Fin m → ℝ) = ((e i : s) : Fin m → ℝ) := by
      simp [b, b_s, Module.Basis.span_apply]
    rw [h1]
    exact hs_sub (e i).2
  let θ₀ : Fin k → Θ := fun i => (hb_mem i).choose
  have hθ₀ : ∀ i : Fin k, γ (θ₀ i) = ((b i : V) : Fin m → ℝ) := fun i => (hb_mem i).choose_spec
  let γ' : Θ → Fin k → ℝ := fun θ i => b.repr ⟨γ θ, Submodule.subset_span ⟨θ, rfl⟩⟩ i
  let B' : T → Ω → Fin k → ℝ := fun t ω i => ∑ j : Fin m, γ (θ₀ i) j * B t ω j
  refine ⟨k, hk_le, γ', B', ?_, ?_, ?_⟩
  · intro t θ ω
    rw [hL t θ ω]
    congr 2
    have hrepr : ∑ i : Fin k, γ' θ i • b i = ⟨γ θ, Submodule.subset_span ⟨θ, rfl⟩⟩ :=
      b.sum_repr ⟨γ θ, Submodule.subset_span ⟨θ, rfl⟩⟩
    have hv : ∑ i : Fin k, γ' θ i • γ (θ₀ i) = γ θ := by
      have hcoe := congrArg (fun x : V => (x : Fin m → ℝ)) hrepr
      simpa [hθ₀] using hcoe
    exact sum_linear_comb_inner (γ θ) (fun i => γ (θ₀ i)) (γ' θ) (B t ω) hv
  · intro i
    exact inner_mem_of_log_mem S (fun _ => γ) B φ L hL hlog hφ (θ₀ i)
  · rw [eq_top_iff]
    intro v _
    have hsingle : ∀ i : Fin k, (Pi.single i (1 : ℝ) : Fin k → ℝ) ∈ Set.range γ' := by
      intro i
      refine ⟨θ₀ i, ?_⟩
      funext l
      have heqV : (⟨γ (θ₀ i), Submodule.subset_span ⟨θ₀ i, rfl⟩⟩ : V) = b i :=
        Subtype.ext (hθ₀ i)
      simp only [γ', heqV, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply, eq_comm]
    have hv_eq : v = ∑ i : Fin k, v i • (Pi.single i (1 : ℝ) : Fin k → ℝ) := by
      funext l
      simp [Pi.single_apply]
    rw [hv_eq]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (hsingle i)

private lemma part2 {T Ω Θ : Type} {m : ℕ} (S : Submodule ℝ (T → Ω → ℝ))
    (γ : Θ → Fin m → ℝ) (B : T → Ω → Fin m → ℝ) (φ : T → Θ → ℝ)
    (L : T → Θ → Ω → ℝ)
    (hL : ∀ t θ ω, L t θ ω = Real.exp ((∑ j : Fin m, γ θ j * B t ω j) + φ t θ))
    (hlog : ∀ θ, (fun t ω => Real.log (L t θ ω)) ∈ S)
    (hφ : ∀ θ, (fun t (_ : Ω) => φ t θ) ∈ S)
    (hspan : Submodule.span ℝ (Set.range γ) = ⊤)
    (j : Fin m) :
    (fun t ω => B t ω j) ∈ S := by
  have hej : (Pi.single j (1 : ℝ) : Fin m → ℝ) ∈ Submodule.span ℝ (Set.range γ) := by
    rw [hspan]
    trivial
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hej
  have hmem : ∑ θ ∈ c.support, c θ • (fun t ω => ∑ l : Fin m, γ θ l * B t ω l) ∈ S :=
    S.sum_mem fun θ _ => S.smul_mem (c θ)
      (inner_mem_of_log_mem S (fun _ => γ) B φ L hL hlog hφ θ)
  have heq :
      (∑ θ ∈ c.support, c θ • (fun t ω => ∑ l : Fin m, γ θ l * B t ω l)) =
        (fun t ω => B t ω j) := by
    funext t ω
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ θ ∈ c.support, c θ * (∑ l : Fin m, γ θ l * B t ω l)
          = ∑ θ ∈ c.support, ∑ l : Fin m, (c θ * γ θ l) * B t ω l := by
            refine Finset.sum_congr rfl fun θ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => (mul_assoc _ _ _).symm
      _ = ∑ l : Fin m, ∑ θ ∈ c.support, (c θ * γ θ l) * B t ω l := Finset.sum_comm
      _ = ∑ l : Fin m, (∑ θ ∈ c.support, c θ * γ θ l) * B t ω l := by
            refine Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ l : Fin m, (c.sum (fun θ r => r • γ θ) l) * B t ω l := by
            refine Finset.sum_congr rfl fun l _ => ?_
            simp [Finsupp.sum]
      _ = ∑ l : Fin m, (Pi.single j (1 : ℝ) : Fin m → ℝ) l * B t ω l := by rw [hc]
      _ = B t ω j := by simp [Pi.single_apply]
  rwa [heq] at hmem

private lemma part3 {T Ω Θ : Type} {m k : ℕ} (S : Submodule ℝ (T → Ω → ℝ))
    (γ : T → Θ → Fin m → ℝ) (B : T → Ω → Fin m → ℝ) (φ : T → Θ → ℝ)
    (L : T → Θ → Ω → ℝ) (θ₀ : Fin k → Θ)
    (hL : ∀ t θ ω, L t θ ω = Real.exp ((∑ j : Fin m, γ t θ j * B t ω j) + φ t θ))
    (hlog : ∀ θ, (fun t ω => Real.log (L t θ ω)) ∈ S)
    (hφ : ∀ θ, (fun t (_ : Ω) => φ t θ) ∈ S)
    (hspan : ∀ t θ, γ t θ ∈ Submodule.span ℝ (Set.range (fun i : Fin k => γ t (θ₀ i)))) :
    ∃ (γ' : T → Θ → Fin k → ℝ) (B' : T → Ω → Fin k → ℝ),
      (∀ t θ ω, L t θ ω = Real.exp ((∑ i : Fin k, γ' t θ i * B' t ω i) + φ t θ)) ∧
      (∀ i : Fin k, (fun t ω => B' t ω i) ∈ S) := by
  have hex : ∀ t θ, ∃ c : Fin k → ℝ, ∑ i : Fin k, c i • γ t (θ₀ i) = γ t θ := by
    intro t θ
    obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hspan t θ)
    refine ⟨fun i => f i, ?_⟩
    simpa [Finsupp.sum_fintype] using hf
  let γ' : T → Θ → Fin k → ℝ := fun t θ => (hex t θ).choose
  let B' : T → Ω → Fin k → ℝ := fun t ω i => ∑ j : Fin m, γ t (θ₀ i) j * B t ω j
  refine ⟨γ', B', ?_, ?_⟩
  · intro t θ ω
    rw [hL t θ ω]
    congr 2
    exact sum_linear_comb_inner (γ t θ) (fun i => γ t (θ₀ i)) (γ' t θ) (B t ω)
      (hex t θ).choose_spec
  · intro i
    exact inner_mem_of_log_mem S γ B φ L hL hlog hφ (θ₀ i)

end OMA.P_mo_236521

theorem OMA.solution : type_of% @OMA.S_mo_236521.main :=
  ⟨OMA.P_mo_236521.part1, OMA.P_mo_236521.part2, OMA.P_mo_236521.part3⟩
