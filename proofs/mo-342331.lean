import OMAStatements.S_mo_342331

/-!
# Proof for MathOverflow 342331

Resolves Questions 2 and 3 of MO 342331 over any field `k` of characteristic zero
using the short exact sequence `1 → FreeGroup ℤ → FreeGroup ℤ ⋊ FreeGroup (Fin 2)
→ FreeGroup (Fin 2) → 1`.
-/

namespace OMA.P_mo_342331

open OMA.S_mo_342331

noncomputable section

/-! ### Part 1: Representative functions -/

lemma finiteDimensional_of_le {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {U W : Submodule k V} [FiniteDimensional k W] (h : U ≤ W) :
    FiniteDimensional k U :=
  Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

lemma isRepFun_of_le {k G : Type*} [Field k] [Group G] {f : G → k}
    (W : Submodule k (G → k)) [FiniteDimensional k W]
    (h : ∀ a : G, rightTranslate a f ∈ W) : IsRepFun k f := by
  refine finiteDimensional_of_le (W := W) ?_
  rw [Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  exact h a

lemma isRepFun_const (k : Type*) [Field k] {G : Type*} [Group G] (c : k) :
    IsRepFun k (fun _ : G => c) := by
  have hfin : Set.Finite ({fun _ : G => c} : Set (G → k)) := Set.finite_singleton _
  have : FiniteDimensional k (Submodule.span k ({fun _ : G => c} : Set (G → k))) :=
    FiniteDimensional.span_of_finite k hfin
  refine isRepFun_of_le (Submodule.span k ({fun _ : G => c} : Set (G → k))) ?_
  intro a
  exact Submodule.subset_span (Set.mem_singleton _)

lemma isRepFun_rightTranslate {k G : Type*} [Field k] [Group G] {f : G → k}
    (hf : IsRepFun k f) (b : G) : IsRepFun k (rightTranslate b f) := by
  have : FiniteDimensional k (Submodule.span k (Set.range (fun a : G => rightTranslate a f))) := hf
  refine isRepFun_of_le (Submodule.span k (Set.range (fun a : G => rightTranslate a f))) ?_
  intro a
  have hEq : rightTranslate a (rightTranslate b f) = rightTranslate (a * b) f := by
    ext g; simp [rightTranslate, mul_assoc]
  rw [hEq]
  exact Submodule.subset_span ⟨a * b, rfl⟩

lemma isRepFun_matrixCoeff {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V) (v : V) (ℓ : V →ₗ[k] k) :
    IsRepFun k (fun g => ℓ (ρ g v)) := by
  let Φ : V →ₗ[k] (G → k) :=
    { toFun := fun w g => ℓ (ρ g w)
      map_add' := fun w₁ w₂ => by ext g; simp [map_add]
      map_smul' := fun c w => by ext g; simp [map_smul] }
  have : FiniteDimensional k (LinearMap.range Φ) := Module.Finite.range Φ
  refine isRepFun_of_le (LinearMap.range Φ) ?_
  intro a
  refine ⟨ρ a v, ?_⟩
  ext g
  simp [Φ, rightTranslate, map_mul]

lemma isRepFun_comul {k G : Type*} [Field k] [Group G] {f : G → k} (hf : IsRepFun k f) :
    ∃ (m : ℕ) (φ ψ : Fin m → G → k),
      (∀ i, IsRepFun k (φ i)) ∧
      (∀ i, IsRepFun k (ψ i)) ∧
      ∀ x y : G, f (x * y) = ∑ i : Fin m, φ i x * ψ i y := by
  let W := Submodule.span k (Set.range (fun a : G => rightTranslate a f))
  have : FiniteDimensional k W := hf
  let m := Module.finrank k W
  let B : Module.Basis (Fin m) k W := Module.finBasis k W
  let φ : Fin m → G → k := fun i => (B i : G → k)
  let ψ : Fin m → G → k := fun i y =>
    B.repr ⟨rightTranslate y f, Submodule.subset_span ⟨y, rfl⟩⟩ i
  have hmul : ∀ x y : G, f (x * y) = ∑ i : Fin m, φ i x * ψ i y := by
    intro x y
    have hsum := B.sum_repr ⟨rightTranslate y f, Submodule.subset_span ⟨y, rfl⟩⟩
    have hval := congrArg (fun (u : W) => (u : G → k) x) hsum
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hval
    calc f (x * y) = (rightTranslate y f) x := rfl
      _ = ∑ i : Fin m, ψ i y * φ i x := hval.symm
      _ = ∑ i : Fin m, φ i x * ψ i y := Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hRmem : ∀ (u : W) (b : G), rightTranslate b (u : G → k) ∈ W := by
    intro u b
    refine Submodule.span_induction ?_ ?_ ?_ ?_ u.2
    · rintro _ ⟨a, rfl⟩
      have hEq : rightTranslate b (rightTranslate a f) = rightTranslate (b * a) f := by
        ext g; simp [rightTranslate, mul_assoc]
      rw [hEq]
      exact Submodule.subset_span ⟨b * a, rfl⟩
    · have : rightTranslate b (0 : G → k) = 0 := by ext g; rfl
      rw [this]; exact W.zero_mem
    · intro x y _ _ hx hy
      have : rightTranslate b (x + y) = rightTranslate b x + rightTranslate b y := by ext g; rfl
      rw [this]; exact W.add_mem hx hy
    · intro c x _ hx
      have : rightTranslate b (c • x) = c • rightTranslate b x := by ext g; rfl
      rw [this]; exact W.smul_mem c hx
  have hφ : ∀ i, IsRepFun k (φ i) := fun i => isRepFun_of_le W (fun b => hRmem (B i) b)
  have hψ : ∀ l, IsRepFun k (ψ l) := by
    intro l
    let θ : Fin m → G → k := fun j y =>
      B.repr ⟨rightTranslate y (B j : G → k), hRmem (B j) y⟩ l
    let U := Submodule.span k (Set.range θ)
    have : FiniteDimensional k U := FiniteDimensional.span_of_finite k (Set.finite_range θ)
    refine isRepFun_of_le U ?_
    intro b
    have hEq : rightTranslate b (ψ l) = ∑ j : Fin m, ψ j b • θ j := by
      ext y
      have hRb : (⟨rightTranslate (y * b) f, Submodule.subset_span ⟨y * b, rfl⟩⟩ : W) =
          ∑ j : Fin m, ψ j b • ⟨rightTranslate y (B j : G → k), hRmem (B j) y⟩ := by
        apply Subtype.ext
        ext x
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, rightTranslate]
        rw [← mul_assoc, hmul (x * y) b]
        refine Finset.sum_congr rfl (fun j _ => mul_comm _ _)
      have hrepr := congrArg (fun u : W => B.repr u l) hRb
      rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at hrepr
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hrepr
      simpa [rightTranslate, ψ, θ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hrepr
    rw [hEq]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  exact ⟨m, φ, ψ, hφ, hψ, hmul⟩

lemma isRepFun_twoSided_finiteDimensional {k G : Type*} [Field k] [Group G] {f : G → k}
    (hf : IsRepFun k f) :
    ∃ U : Submodule k (G → k), FiniteDimensional k U ∧
      ∀ a b : G, (fun g => f (a * g * b)) ∈ U := by
  obtain ⟨m, φ, ψ, _, hψ, hmul⟩ := isRepFun_comul hf
  let Wi : Fin m → Submodule k (G → k) := fun i =>
    Submodule.span k (Set.range (fun a : G => rightTranslate a (ψ i)))
  let U : Submodule k (G → k) := Finset.univ.sup Wi
  have hfinU : ∀ s : Finset (Fin m), FiniteDimensional k (s.sup Wi : Submodule k (G → k)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · rw [Finset.sup_empty]; infer_instance
    · intro i t _ ih
      rw [Finset.sup_insert]
      have : FiniteDimensional k (Wi i) := hψ i
      have : FiniteDimensional k (t.sup Wi : Submodule k (G → k)) := ih
      infer_instance
  refine ⟨U, hfinU Finset.univ, ?_⟩
  intro a b
  have hEq : (fun g => f (a * g * b)) =
      ∑ i : Fin m, φ i a • rightTranslate b (ψ i) := by
    ext g
    rw [mul_assoc, hmul a (g * b)]
    simp [rightTranslate]
  rw [hEq]
  refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
  exact (Finset.le_sup (f := Wi) (Finset.mem_univ i)) (Submodule.subset_span ⟨b, rfl⟩)

lemma isRepFun_conj_shift_finiteDimensional {k G : Type*} [Field k] [Group G] {f : G → k}
    (hf : IsRepFun k f) (t v : G) :
    ∃ U : Submodule k (ℤ → k), FiniteDimensional k U ∧
      ∀ s : ℤ, (fun d : ℤ => f (t ^ (d + s) * v * t ^ (-(d + s)))) ∈ U := by
  obtain ⟨W, hW, hmem⟩ := isRepFun_twoSided_finiteDimensional hf
  have : FiniteDimensional k W := hW
  let Ψ : (G → k) →ₗ[k] (ℤ → k) :=
    { toFun := fun h d => h (t ^ d * v * t ^ (-d))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : FiniteDimensional k (W.map Ψ) := Module.Finite.map W Ψ
  refine ⟨W.map Ψ, inferInstance, ?_⟩
  intro s
  refine ⟨fun g => f (t ^ s * g * t ^ (-s)), hmem (t ^ s) (t ^ (-s)), ?_⟩
  ext d
  simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : t ^ s * (t ^ d * v * t ^ (-d)) * t ^ (-s) = t ^ (d + s) * v * t ^ (-(d + s)) := by
    rw [show d + s = s + d from add_comm d s, zpow_add, neg_add, zpow_add]
    group
  rw [h1]

lemma not_finiteDimensional_delta_shifts {k : Type*} [Field k] (U : Submodule k (ℤ → k))
    [FiniteDimensional k U]
    (h : ∀ s : ℤ, (fun d : ℤ => if d + s = 0 then (1 : k) else 0) ∈ U) : False := by
  let m := Module.finrank k U + 1
  let e : Fin m → U := fun j =>
    ⟨fun d : ℤ => if d + (j.val : ℤ) = 0 then (1 : k) else 0, h (j.val : ℤ)⟩
  have hli : LinearIndependent k e := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j₀
    have hval := congrArg (fun u : U => (u : ℤ → k) (-(j₀.val : ℤ))) ha
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, e] at hval
    have hsum : (∑ j : Fin m, a j * (if -(j₀.val : ℤ) + (j.val : ℤ) = 0 then (1 : k) else 0)) =
        a j₀ := by
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hne
        have hnz : -(j₀.val : ℤ) + (j.val : ℤ) ≠ 0 := by
          intro heq
          apply hne
          apply Fin.ext
          omega
        simp [hnz]
      · intro habs; exact False.elim (habs (Finset.mem_univ j₀))
    rw [hsum] at hval
    exact hval
  have hle := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin, m] at hle
  omega

/-! ### Part 2: Simplicial differential identities and `AlgCochain` stability -/

lemma cochainDiff_apply {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (n : ℕ) (c : Cochain G V n) (g : Fin (n + 1) → G) :
    cochainDiff ρ n c g =
      ρ (g 0) (c (fun j => g j.succ)) +
      ∑ i : Fin n, ((-1 : k) ^ (i.val + 1)) • c (faceMul i g) +
      ((-1 : k) ^ (n + 1)) • c (fun j => g j.castSucc) := by
  simp [cochainDiff, LinearMap.sum_apply, Finset.sum_apply]

def faceAction {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) {n : ℕ} (i : Fin (n + 2))
    (c : Cochain G V n) (g : Fin (n + 1) → G) : V :=
  if h0 : i.val = 0 then
    ρ (g 0) (c (fun j => g j.succ))
  else if h1 : i.val < n + 1 then
    c (faceMul ⟨i.val - 1, by omega⟩ g)
  else
    c (fun j => g j.castSucc)

lemma cochainDiff_eq_sum_faceAction {k G V : Type*} [Field k] [Group G] [AddCommGroup V]
    [Module k V] (ρ : Representation k G V) (n : ℕ) (c : Cochain G V n) (g : Fin (n + 1) → G) :
    cochainDiff ρ n c g = ∑ i : Fin (n + 2), ((-1 : k) ^ i.val) • faceAction ρ i c g := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [cochainDiff_apply, Fin.val_zero, pow_zero, one_smul, Fin.val_succ,
    Fin.val_castSucc, Fin.val_last]
  have h0 : faceAction ρ (0 : Fin (n + 2)) c g = ρ (g 0) (c (fun j => g j.succ)) := by
    simp [faceAction]
  have hlast : faceAction ρ (Fin.last n).succ c g = c (fun j => g j.castSucc) := by
    simp [faceAction]
  have hmid : ∀ i : Fin n,
      faceAction ρ i.castSucc.succ c g = c (faceMul i g) := by
    intro i
    have hlt : i.val + 1 < n + 1 := by omega
    simp [faceAction, hlt]
  rw [h0, hlast]
  have hsum :
      (∑ i : Fin n, ((-1 : k) ^ (i.val + 1)) • faceAction ρ i.castSucc.succ c g) =
      ∑ i : Fin n, ((-1 : k) ^ (i.val + 1)) • c (faceMul i g) :=
    Finset.sum_congr rfl (fun i _ => by rw [hmid i])
  rw [hsum, add_assoc]

lemma faceMul_succ_comm {G : Type*} [Group G] {n : ℕ} (a : Fin n) (g : Fin (n + 2) → G) :
    faceMul a (fun j => g j.succ) = fun j => faceMul a.succ g j.succ := by
  ext l
  dsimp only [faceMul]
  by_cases h1 : l.val < a.val
  · have h1' : l.succ.val < a.succ.val := by simp [h1]
    simp only [h1, h1', ↓reduceIte]
    rfl
  · by_cases h2 : l.val = a.val
    · have h1' : ¬ l.succ.val < a.succ.val := by simp; omega
      have h2' : l.succ.val = a.succ.val := by simp [h2]
      rw [if_neg h1, if_pos h2, if_neg h1', if_pos h2']
      rfl
    · have h1' : ¬ l.succ.val < a.succ.val := by simp; omega
      have h2' : l.succ.val ≠ a.succ.val := by simp; omega
      simp only [h1, h2, h1', h2', ↓reduceIte]

lemma faceMul_faceMul {G : Type*} [Group G] {n : ℕ} (a b : Fin n) (hab : a.val ≤ b.val)
    (g : Fin (n + 2) → G) :
    faceMul b (faceMul a.castSucc g) = faceMul a (faceMul b.succ g) := by
  ext l
  by_cases heq_ab : a = b
  · subst heq_ab
    dsimp only [faceMul]
    by_cases hlt : l.val < a.val
    · have h1 : l.castSucc.val < a.castSucc.val := by simp [hlt]
      have h2 : l.castSucc.val < a.succ.val := by simp; omega
      simp only [hlt, h1, h2, ↓reduceIte]
    · by_cases heq : l.val = a.val
      · have h1 : ¬ a.castSucc.val < a.castSucc.val := lt_irrefl _
        have h2 : ¬ a.succ.val < a.castSucc.val := by simp
        have h3 : a.succ.val ≠ a.castSucc.val := by simp
        have h4 : a.castSucc.val < a.succ.val := by simp
        have h5 : ¬ a.succ.val < a.succ.val := lt_irrefl _
        rw [if_neg hlt, if_pos heq, if_neg hlt, if_pos heq]
        rw [if_neg h1, if_pos rfl, if_neg h2, if_neg h3, if_pos h4, if_neg h5, if_pos rfl]
        rw [mul_assoc]
        rfl
      · have h1 : ¬ l.succ.val < a.castSucc.val := by simp; omega
        have h2 : l.succ.val ≠ a.castSucc.val := by simp; omega
        have h3 : ¬ l.succ.val < a.succ.val := by simp; omega
        have h4 : l.succ.val ≠ a.succ.val := by simp; omega
        simp only [hlt, heq, h1, h2, h3, h4, ↓reduceIte]
  · have hlt_ab : a.val < b.val := by
      have : a.val ≠ b.val := fun h => heq_ab (Fin.ext h)
      omega
    dsimp only [faceMul]
    by_cases hlb : l.val < b.val
    · by_cases hla : l.val < a.val
      · have h1 : l.castSucc.val < a.castSucc.val := by simp [hla]
        have h2 : l.castSucc.val < b.succ.val := by simp; omega
        simp only [hlb, hla, h1, h2, ↓reduceIte]
      · by_cases hea : l.val = a.val
        · have h1 : ¬ l.castSucc.val < a.castSucc.val := by simp; omega
          have h2 : l.castSucc.val = a.castSucc.val := by simp [hea]
          have h3 : a.castSucc.val < b.succ.val := by simp; omega
          have h4 : a.succ.val < b.succ.val := by simp; omega
          rw [if_pos hlb, if_neg hla, if_pos hea, if_neg h1, if_pos h2, if_pos h3, if_pos h4]
          rfl
        · have h1 : ¬ l.castSucc.val < a.castSucc.val := by simp; omega
          have h2 : l.castSucc.val ≠ a.castSucc.val := by simp; omega
          have h3 : l.succ.val < b.succ.val := by simp; omega
          simp only [hlb, hla, hea, h1, h2, h3, ↓reduceIte]
          rfl
    · by_cases heb : l.val = b.val
      · have hla : ¬ l.val < a.val := by omega
        have hea : l.val ≠ a.val := by omega
        have h1 : ¬ b.castSucc.val < a.castSucc.val := by simp; omega
        have h2 : b.castSucc.val ≠ a.castSucc.val := by simp; omega
        have h3 : ¬ b.succ.val < a.castSucc.val := by simp; omega
        have h4 : b.succ.val ≠ a.castSucc.val := by simp; omega
        have h5 : ¬ l.succ.val < b.succ.val := by simp; omega
        have h6 : l.succ.val = b.succ.val := by simp [heb]
        rw [if_neg hlb, if_pos heb, if_neg hla, if_neg hea,
          if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]
        rfl
      · have hla : ¬ l.val < a.val := by omega
        have hea : l.val ≠ a.val := by omega
        have h1 : ¬ l.succ.val < a.castSucc.val := by simp; omega
        have h2 : l.succ.val ≠ a.castSucc.val := by simp; omega
        have h3 : ¬ l.succ.val < b.succ.val := by simp; omega
        have h4 : l.succ.val ≠ b.succ.val := by simp; omega
        simp only [hlb, heb, hla, hea, h1, h2, h3, h4, ↓reduceIte]

lemma faceMul_castSucc_comm {G : Type*} [Group G] {n : ℕ} (a : Fin n) (g : Fin (n + 2) → G) :
    faceMul a (fun j => g j.castSucc) = fun j => faceMul a.castSucc g j.castSucc := by
  ext l
  dsimp only [faceMul]
  by_cases h1 : l.val < a.val
  · have h1' : l.castSucc.val < a.castSucc.val := by simp [h1]
    simp only [h1, h1', ↓reduceIte]
  · by_cases h2 : l.val = a.val
    · have h1' : ¬ l.castSucc.val < a.castSucc.val := by simp; omega
      have h2' : l.castSucc.val = a.castSucc.val := by simp [h2]
      rw [if_neg h1, if_pos h2, if_neg h1', if_pos h2']
      rfl
    · have h1' : ¬ l.castSucc.val < a.castSucc.val := by simp; omega
      have h2' : l.castSucc.val ≠ a.castSucc.val := by simp; omega
      simp only [h1, h2, h1', h2', ↓reduceIte]
      rfl

lemma faceAction_faceAction {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) {n : ℕ} (i j : Fin (n + 2)) (hij : i.val ≤ j.val)
    (c : Cochain G V n) (g : Fin (n + 2) → G) :
    faceAction ρ i.castSucc (faceAction ρ j c) g =
      faceAction ρ j.succ (faceAction ρ i c) g := by
  unfold faceAction
  by_cases hi0 : i.val = 0
  · by_cases hj0 : j.val = 0
    · simp only [Fin.val_castSucc, Fin.val_succ, hi0, hj0, ↓reduceDIte, Nat.zero_add,
        Nat.one_ne_zero, Nat.lt_add_left_iff_pos, Nat.zero_lt_succ, Nat.sub_self]
      have hmul : ρ (g 0) (ρ (g (Fin.succ 0)) (c (fun l => g l.succ.succ))) =
          ρ (g 0 * g (Fin.succ 0)) (c (fun l => g l.succ.succ)) := by
        rw [map_mul]; rfl
      rw [hmul]
      have hf0 : faceMul (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) g 0 = g 0 * g (Fin.succ 0) := by
        simp [faceMul]
      have hfs : (fun l : Fin n => faceMul (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) g l.succ) =
          fun l : Fin n => g l.succ.succ := by
        ext l; simp [faceMul]
      rw [hf0, hfs]
    · by_cases hj1 : j.val < n + 1
      · have hj2 : j.val + 1 < n + 2 := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, hi0, hj0, hj1, hj2, ↓reduceDIte,
          Nat.add_eq_zero_iff, one_ne_zero, and_false]
        let a : Fin n := ⟨j.val - 1, by omega⟩
        have ha_succ : (⟨j.val + 1 - 1, by omega⟩ : Fin (n + 1)) = a.succ := by
          apply Fin.ext; simp [a]; omega
        rw [ha_succ]
        have hf0 : faceMul a.succ g 0 = g 0 := by
          dsimp only [faceMul]
          simp
        rw [hf0]
        congr 1
        exact congrArg c (faceMul_succ_comm a g)
      · have hj2 : ¬ j.val + 1 < n + 2 := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, hi0, hj0, hj1, hj2, ↓reduceDIte,
          Nat.add_eq_zero_iff, one_ne_zero, and_false]
        rfl
  · have hi1 : i.val < n + 2 := by omega
    by_cases hi_mid : i.val < n + 1
    · by_cases hj_mid : j.val < n + 1
      · have hj0 : j.val ≠ 0 := by omega
        have hj2 : j.val + 1 < n + 2 := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, hi0, hi1, hi_mid, hj0, hj_mid, hj2,
          ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        let a : Fin n := ⟨i.val - 1, by omega⟩
        let b : Fin n := ⟨j.val - 1, by omega⟩
        have ha_cs : (⟨i.val - 1, by omega⟩ : Fin (n + 1)) = a.castSucc := by apply Fin.ext; rfl
        have hb_sc : (⟨j.val + 1 - 1, by omega⟩ : Fin (n + 1)) = b.succ := by
          apply Fin.ext; simp [b]; omega
        rw [ha_cs, hb_sc]
        exact congrArg c (faceMul_faceMul a b (by simp [a, b]; omega) g)
      · have hj0 : j.val ≠ 0 := by omega
        have hj2 : ¬ j.val + 1 < n + 2 := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, hi0, hi1, hi_mid, hj0, hj_mid, hj2,
          ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        let a : Fin n := ⟨i.val - 1, by omega⟩
        have ha_cs : (⟨i.val - 1, by omega⟩ : Fin (n + 1)) = a.castSucc := by apply Fin.ext; rfl
        rw [ha_cs]
        exact congrArg c (faceMul_castSucc_comm a g).symm
    · have hj0 : j.val ≠ 0 := by omega
      have hj_mid : ¬ j.val < n + 1 := by omega
      have hj2 : ¬ j.val + 1 < n + 2 := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, hi0, hi1, hi_mid, hj0, hj_mid, hj2,
        ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      congr 1
      ext l
      dsimp only [faceMul]
      have hlt : l.castSucc.val < (⟨i.val - 1, by omega⟩ : Fin (n + 1)).val := by
        simp; omega
      simp only [hlt, ↓reduceIte]

lemma cochainDiff_comp {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (n : ℕ) (c : Cochain G V n) :
    cochainDiff ρ (n + 1) (cochainDiff ρ n c) = 0 := by
  ext g
  simp only [Pi.zero_apply, cochainDiff_eq_sum_faceAction]
  have hinner : cochainDiff ρ n c =
      fun h => ∑ b : Fin (n + 2), ((-1 : k) ^ b.val) • faceAction ρ b c h := by
    ext h; exact cochainDiff_eq_sum_faceAction ρ n c h
  rw [hinner]
  have hlin : ∀ (a : Fin (n + 3)),
      faceAction ρ a (fun h => ∑ b : Fin (n + 2), ((-1 : k) ^ b.val) • faceAction ρ b c h) g =
      ∑ b : Fin (n + 2), ((-1 : k) ^ b.val) • faceAction ρ a (faceAction ρ b c) g := by
    intro a
    unfold faceAction
    split_ifs
    · rw [map_sum]
      refine Finset.sum_congr rfl (fun b _ => map_smul _ _ _)
    · rfl
    · rfl
  have hrew :
      (∑ a : Fin (n + 3), ((-1 : k) ^ a.val) •
        faceAction ρ a (fun h => ∑ b : Fin (n + 2), ((-1 : k) ^ b.val) • faceAction ρ b c h) g) =
      ∑ a : Fin (n + 3), ∑ b : Fin (n + 2),
        ((-1 : k) ^ (a.val + b.val)) • faceAction ρ a (faceAction ρ b c) g := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [hlin a, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [smul_smul, ← pow_add]
  rw [hrew, ← Finset.sum_product']
  let S : Finset (Fin (n + 3) × Fin (n + 2)) := Finset.univ
  have hsplit : S = S.filter (fun p => p.1.val ≤ p.2.val) ∪
      S.filter (fun p => ¬ p.1.val ≤ p.2.val) := by
    ext p; simp [S]; omega
  have hdisj : Disjoint (S.filter (fun p => p.1.val ≤ p.2.val))
      (S.filter (fun p => ¬ p.1.val ≤ p.2.val)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h2.2 h1.2
  rw [show (Finset.univ : Finset (Fin (n + 3))) ×ˢ (Finset.univ : Finset (Fin (n + 2))) = S from
    Finset.univ_product_univ, hsplit, Finset.sum_union hdisj]
  have hbij :
      (∑ p ∈ S.filter (fun p => ¬ p.1.val ≤ p.2.val),
        ((-1 : k) ^ (p.1.val + p.2.val)) • faceAction ρ p.1 (faceAction ρ p.2 c) g) =
      ∑ p ∈ S.filter (fun p => p.1.val ≤ p.2.val),
        - (((-1 : k) ^ (p.1.val + p.2.val)) • faceAction ρ p.1 (faceAction ρ p.2 c) g) := by
    refine Finset.sum_nbij (fun p => (p.2.castSucc, ⟨p.1.val - 1, by
        have := p.1.isLt; omega⟩)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Fin.val_castSucc] at hp ⊢
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at hp₁ hp₂
      dsimp only at heq
      have h1 := congrArg (fun q => q.1.val) heq
      have h2 := congrArg (fun q => q.2.val) heq
      simp only [Fin.val_castSucc] at h1
      dsimp only at h2
      apply Prod.ext
      · apply Fin.ext; omega
      · apply Fin.ext; exact h1
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at hq
      refine ⟨(q.2.succ, ⟨q.1.val, by omega⟩), ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S]
        simp; omega
      · apply Prod.ext <;> apply Fin.ext <;> simp
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hp
      let i : Fin (n + 2) := p.2
      let j : Fin (n + 2) := ⟨p.1.val - 1, by have := p.1.isLt; omega⟩
      have hij : i.val ≤ j.val := by dsimp [i, j]; omega
      have hp1 : p.1 = j.succ := by apply Fin.ext; dsimp [j]; omega
      have hfa := faceAction_faceAction ρ i j hij c g
      change ((-1 : k) ^ (p.1.val + i.val)) • faceAction ρ p.1 (faceAction ρ i c) g =
        - (((-1 : k) ^ (i.castSucc.val + j.val)) • faceAction ρ i.castSucc (faceAction ρ j c) g)
      rw [hp1, ← hfa, Fin.val_castSucc]
      have hexp : j.succ.val + i.val = (i.val + j.val) + 1 := by rw [Fin.val_succ]; omega
      rw [hexp, pow_succ, mul_neg_one, neg_smul]
  rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

def IsLocallyFinite (k : Type*) [Field k] {G M : Type*} [Group G] [AddCommGroup M] [Module k M]
    (ρ : Representation k G M) : Prop :=
  ∀ m : M, FiniteDimensional k (Submodule.span k (Set.range (fun g : G => ρ g m)))

lemma isLocallyFinite_of_finiteDimensional {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k G V) :
    IsLocallyFinite k ρ := fun _ => inferInstance

lemma algCochain_mem_of_gen {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {n : ℕ} (f : Fin n → G → k) (v : V) (hf : ∀ i, IsRepFun k (f i)) :
    (fun g : Fin n → G => (∏ i : Fin n, f i (g i)) • v) ∈ AlgCochain k G V n :=
  Submodule.subset_span ⟨f, v, hf, rfl⟩

lemma algCochain_map_linear {k G M₁ M₂ : Type*} [Field k] [Group G]
    [AddCommGroup M₁] [Module k M₁] [AddCommGroup M₂] [Module k M₂]
    (L : M₁ →ₗ[k] M₂) {n : ℕ} {c : Cochain G M₁ n} (hc : c ∈ AlgCochain k G M₁ n) :
    (fun g : Fin n → G => L (c g)) ∈ AlgCochain k G M₂ n := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨f, v, hf, rfl⟩
    have hEq : (fun g : Fin n → G => L ((∏ i : Fin n, f i (g i)) • v)) =
        (fun g : Fin n → G => (∏ i : Fin n, f i (g i)) • L v) := by
      ext g; exact map_smul L _ _
    rw [hEq]
    exact algCochain_mem_of_gen f (L v) hf
  · have : (fun g : Fin n → G => L ((0 : Cochain G M₁ n) g)) = 0 := by ext g; simp
    rw [this]; exact (AlgCochain k G M₂ n).zero_mem
  · intro x y _ _ hx hy
    have : (fun g : Fin n → G => L ((x + y) g)) =
        (fun g => L (x g)) + (fun g => L (y g)) := by
      ext g; exact map_add L _ _
    rw [this]; exact (AlgCochain k G M₂ n).add_mem hx hy
  · intro a x _ hx
    have : (fun g : Fin n → G => L ((a • x) g)) = a • (fun g => L (x g)) := by
      ext g; exact map_smul L _ _
    rw [this]; exact (AlgCochain k G M₂ n).smul_mem a hx

lemma cochainDiff_mem_algCochain {k G M : Type*} [Field k] [Group G]
    [AddCommGroup M] [Module k M] {ρ : Representation k G M} (hlf : IsLocallyFinite k ρ)
    {n : ℕ} {c : Cochain G M n} (hc : c ∈ AlgCochain k G M n) :
    cochainDiff ρ n c ∈ AlgCochain k G M (n + 1) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨f, v, hf, rfl⟩
    have hsum : cochainDiff ρ n (fun g => (∏ i : Fin n, f i (g i)) • v) =
        (fun g : Fin (n + 1) → G => (∏ j : Fin n, f j (g j.succ)) • ρ (g 0) v) +
        ∑ i : Fin n, ((-1 : k) ^ (i.val + 1)) •
          (fun g : Fin (n + 1) → G => (∏ j : Fin n, f j (faceMul i g j)) • v) +
        ((-1 : k) ^ (n + 1)) •
          (fun g : Fin (n + 1) → G => (∏ j : Fin n, f j (g j.castSucc)) • v) := by
      ext g
      simp only [cochainDiff_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, map_smul]
    rw [hsum]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · let W := Submodule.span k (Set.range (fun g : G => ρ g v))
      have : FiniteDimensional k W := hlf v
      have hWinv : ∀ (g : G) (w : W), ρ g (w : M) ∈ W := by
        intro g w
        refine Submodule.span_induction ?_ ?_ ?_ ?_ w.2
        · rintro _ ⟨h, rfl⟩
          have : ρ g (ρ h v) = ρ (g * h) v := by rw [map_mul]; rfl
          rw [this]; exact Submodule.subset_span ⟨g * h, rfl⟩
        · simp [W.zero_mem]
        · intro x y _ _ hx hy; rw [map_add]; exact W.add_mem hx hy
        · intro a x _ hx; rw [map_smul]; exact W.smul_mem a hx
      let ρW : Representation k G W :=
        { toFun := fun g =>
            { toFun := fun w => ⟨ρ g w, hWinv g w⟩
              map_add' := fun x y => Subtype.ext (map_add _ _ _)
              map_smul' := fun a x => Subtype.ext (map_smul _ _ _) }
          map_one' := by ext w; simp
          map_mul' := fun g₁ g₂ => by ext w; simp [map_mul] }
      let d := Module.finrank k W
      let B : Module.Basis (Fin d) k W := Module.finBasis k W
      have hv_mem : v ∈ W := Submodule.subset_span ⟨(1 : G), by simp⟩
      let vW : W := ⟨v, hv_mem⟩
      have hrep : ∀ g : G, ρ g v = ∑ l : Fin d, (B.repr (ρW g vW) l) • (B l : M) := by
        intro g
        have h2 := congrArg (fun u : W => (u : M)) (B.sum_repr (ρW g vW))
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at h2
        exact h2.symm
      have hEq : (fun g : Fin (n + 1) → G => (∏ j : Fin n, f j (g j.succ)) • ρ (g 0) v) =
          ∑ l : Fin d, (fun g : Fin (n + 1) → G =>
            (∏ i : Fin (n + 1),
              (Fin.cases (motive := fun _ => G → k) (fun x => B.repr (ρW x vW) l) f i) (g i)) •
              (B l : M)) := by
        ext g
        rw [hrep (g 0), Finset.smul_sum]
        simp only [Finset.sum_apply, Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ,
          smul_smul, mul_comm]
      rw [hEq]
      refine Submodule.sum_mem _ (fun l _ => algCochain_mem_of_gen _ _ ?_)
      intro i
      by_cases hi0 : i = 0
      · subst hi0
        simp only [Fin.cases_zero]
        exact isRepFun_matrixCoeff ρW vW ((Finsupp.lapply l).comp B.repr.toLinearMap)
      · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi0
        simp only [Fin.cases_succ]
        exact hf j
    · refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
      obtain ⟨m, φ, ψ, hφ, hψ, hmul⟩ := isRepFun_comul (hf i)
      let F (l : Fin m) : Fin (n + 1) → G → k := fun p =>
        if hlt : p.val < i.val then f ⟨p.val, by omega⟩
        else if heq : p.val = i.val then φ l
        else if heq2 : p.val = i.val + 1 then ψ l
        else f ⟨p.val - 1, by omega⟩
      have hEq : (fun g : Fin (n + 1) → G => (∏ j : Fin n, f j (faceMul i g j)) • v) =
          ∑ l : Fin m, (fun g : Fin (n + 1) → G => (∏ p : Fin (n + 1), F l p (g p)) • v) := by
        ext g
        simp only [Finset.sum_apply, ← Finset.sum_smul]
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin n => f j (faceMul i g j))
          (Finset.mem_univ i)]
        have hfi : faceMul i g i = g i.castSucc * g i.succ := by simp [faceMul]
        rw [hfi, hmul, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        let s : Finset (Fin (n + 1)) := {i.castSucc, i.succ}
        have hdisj : i.castSucc ≠ i.succ := by
          intro heq; have := congrArg Fin.val heq; simp at this
        rw [← Finset.prod_mul_prod_compl s (fun p : Fin (n + 1) => F l p (g p))]
        have hpair : (∏ p ∈ s, F l p (g p)) = φ l (g i.castSucc) * ψ l (g i.succ) := by
          rw [Finset.prod_pair hdisj]
          simp [F]
        rw [hpair]
        congr 1
        refine Finset.prod_nbij (fun j : Fin n =>
            if j.val < i.val then j.castSucc else j.succ) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
          simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, s]
          split_ifs with hlt
          · push Not
            constructor
            · intro heq; have := congrArg Fin.val heq; simp at this; omega
            · intro heq; have := congrArg Fin.val heq; simp at this; omega
          · push Not
            have hgt : i.val < j.val := by
              have : j.val ≠ i.val := fun h => hj (Fin.ext h)
              omega
            constructor
            · intro heq; have := congrArg Fin.val heq; simp at this; omega
            · intro heq; have := congrArg Fin.val heq; simp at this; omega
        · intro j₁ hj₁ j₂ hj₂ heq
          simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hj₁ hj₂
          dsimp only at heq
          split_ifs at heq with h1 h2 h2
          · exact Fin.castSucc_injective _ heq
          · have hv := congrArg Fin.val heq; simp at hv; omega
          · have hv := congrArg Fin.val heq; simp at hv; omega
          · exact Fin.succ_injective _ heq
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
            s] at hp
          push Not at hp
          have hp1 : p.val ≠ i.val := fun h => hp.1 (Fin.ext h)
          have hp2 : p.val ≠ i.val + 1 := fun h => hp.2 (Fin.ext h)
          by_cases hlt : p.val < i.val
          · refine ⟨⟨p.val, by omega⟩, ?_, ?_⟩
            · simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
              intro h; have := congrArg Fin.val h; simp at this; omega
            · simp [hlt]
          · refine ⟨⟨p.val - 1, by omega⟩, ?_, ?_⟩
            · simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
              intro h; have := congrArg Fin.val h; simp at this; omega
            · have hge : ¬ (p.val - 1 < i.val) := by omega
              simp [hge]; apply Fin.ext; simp; omega
        · intro j hj
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
          have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
          by_cases hlt : j.val < i.val
          · simp [faceMul, F, hlt]
          · have hgt : i.val < j.val := by omega
            simp [faceMul, F, hlt, hne, show ¬ j.val + 1 < i.val by omega,
              show j.val + 1 ≠ i.val by omega]
      rw [hEq]
      refine Submodule.sum_mem _ (fun l _ => algCochain_mem_of_gen (F l) v ?_)
      intro p
      dsimp only [F]
      split_ifs
      · exact hf _
      · exact hφ l
      · exact hψ l
      · exact hf _
    · refine Submodule.smul_mem _ _ ?_
      let F : Fin (n + 1) → G → k := Fin.snoc f (fun _ => (1 : k))
      have hEq : (fun g : Fin (n + 1) → G => (∏ j : Fin n, f j (g j.castSucc)) • v) =
          (fun g : Fin (n + 1) → G => (∏ p : Fin (n + 1), F p (g p)) • v) := by
        ext g
        congr 1
        rw [Fin.prod_univ_castSucc]
        simp [F]
      rw [hEq]
      refine algCochain_mem_of_gen F v ?_
      intro p
      by_cases hlast : p = Fin.last n
      · subst hlast
        simpa [F] using isRepFun_const k (1 : k)
      · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hlast
        simpa [F] using hf j
  · simp [(AlgCochain k G M (n + 1)).zero_mem]
  · intro x y _ _ hx hy; rw [map_add]; exact (AlgCochain k G M (n + 1)).add_mem hx hy
  · intro a x _ hx; rw [map_smul]; exact (AlgCochain k G M (n + 1)).smul_mem a hx

/-! ### Part 3: Free groups are algebraically good -/

structure ExtGroup {k G M : Type*} [Field k] [Group G] [AddCommGroup M] [Module k M]
    (ρ : Representation k G M) (c : Cochain G M 2) (hc : cochainDiff ρ 2 c = 0) where
  val : M
  grp : G

namespace ExtGroup

variable {k G M : Type*} [Field k] [Group G] [AddCommGroup M] [Module k M]
variable {ρ : Representation k G M} {c : Cochain G M 2}

lemma cocycle_eq (hc : cochainDiff ρ 2 c = 0) (x y z : G) :
    ρ x (c ![y, z]) - c ![x * y, z] + c ![x, y * z] - c ![x, y] = 0 := by
  have h := congrFun hc ![x, y, z]
  rw [cochainDiff_apply, Fin.sum_univ_two] at h
  have hs0 : (fun j : Fin 2 => (![x, y, z] : Fin 3 → G) j.succ) = ![y, z] := by
    ext j; fin_cases j <;> rfl
  have hs1 : faceMul (0 : Fin 2) ![x, y, z] = ![x * y, z] := by
    ext j; fin_cases j <;> simp [faceMul]
  have hs2 : faceMul (1 : Fin 2) ![x, y, z] = ![x, y * z] := by
    ext j; fin_cases j <;> simp [faceMul]
  have hs3 : (fun j : Fin 2 => (![x, y, z] : Fin 3 → G) j.castSucc) = ![x, y] := by
    ext j; fin_cases j <;> rfl
  rw [hs0, hs1, hs2, hs3] at h
  simp only [Matrix.cons_val_zero, Fin.val_zero, Fin.val_one, Nat.zero_add, pow_one, neg_one_smul,
    show (1 : ℕ) + 1 = 2 by rfl, show (2 : ℕ) + 1 = 3 by rfl,
    show (-1 : k) ^ 2 = 1 by norm_num, show (-1 : k) ^ 3 = -1 by norm_num,
    one_smul, Pi.zero_apply] at h
  rw [← h]
  abel

lemma cocycle_one_left (hc : cochainDiff ρ 2 c = 0) (x : G) : c ![1, x] = c ![1, 1] := by
  have h := cocycle_eq hc 1 1 x
  simp only [map_one, Module.End.one_apply, one_mul] at h
  have hsub : c ![1, x] - c ![1, 1] = 0 := by rw [← h]; abel
  exact sub_eq_zero.mp hsub

lemma cocycle_one_right (hc : cochainDiff ρ 2 c = 0) (x : G) : c ![x, 1] = ρ x (c ![1, 1]) := by
  have h := cocycle_eq hc x 1 1
  simp only [mul_one] at h
  have hsub : ρ x (c ![1, 1]) - c ![x, 1] = 0 := by rw [← h]; abel
  exact (sub_eq_zero.mp hsub).symm

instance (hc : cochainDiff ρ 2 c = 0) : Group (ExtGroup ρ c hc) where
  mul a b := ⟨a.val + ρ a.grp b.val - c ![a.grp, b.grp], a.grp * b.grp⟩
  one := ⟨c ![1, 1], 1⟩
  inv a := ⟨ρ a.grp⁻¹ (c ![a.grp, a.grp⁻¹] + c ![1, 1] - a.val), a.grp⁻¹⟩
  mul_assoc a b d := by
    cases a with | mk v₁ x₁ =>
    cases b with | mk v₂ x₂ =>
    cases d with | mk v₃ x₃ =>
    have h := cocycle_eq hc x₁ x₂ x₃
    have hval :
        v₁ + ρ x₁ v₂ - c ![x₁, x₂] + ρ (x₁ * x₂) v₃ - c ![x₁ * x₂, x₃] =
        v₁ + ρ x₁ (v₂ + ρ x₂ v₃ - c ![x₂, x₃]) - c ![x₁, x₂ * x₃] := by
      simp only [map_add, map_sub, map_mul, Module.End.mul_apply]
      apply sub_eq_zero.mp
      rw [← h]
      abel
    exact congrArg₂ ExtGroup.mk hval (mul_assoc x₁ x₂ x₃)
  one_mul a := by
    cases a with | mk v x =>
    have hval : c ![1, 1] + ρ 1 v - c ![1, x] = v := by
      rw [map_one, Module.End.one_apply, cocycle_one_left hc x]
      abel
    exact congrArg₂ ExtGroup.mk hval (one_mul x)
  mul_one a := by
    cases a with | mk v x =>
    have hval : v + ρ x (c ![1, 1]) - c ![x, 1] = v := by
      rw [cocycle_one_right hc x]
      abel
    exact congrArg₂ ExtGroup.mk hval (mul_one x)
  inv_mul_cancel a := by
    cases a with | mk v x =>
    have h := cocycle_eq hc x⁻¹ x x⁻¹
    rw [inv_mul_cancel, mul_inv_cancel, cocycle_one_left hc x⁻¹, cocycle_one_right hc x⁻¹] at h
    have hval :
        ρ x⁻¹ (c ![x, x⁻¹] + c ![1, 1] - v) + ρ x⁻¹ v - c ![x⁻¹, x] = c ![1, 1] := by
      simp only [map_add, map_sub]
      apply sub_eq_zero.mp
      rw [← h]
      abel
    exact congrArg₂ ExtGroup.mk hval (inv_mul_cancel x)

end ExtGroup

lemma freeGroup_H2_zero {k I M : Type*} [Field k] [AddCommGroup M] [Module k M]
    (ρ : Representation k (FreeGroup I) M) (c : Cochain (FreeGroup I) M 2)
    (hc : cochainDiff ρ 2 c = 0) :
    ∃ b : Cochain (FreeGroup I) M 1, cochainDiff ρ 1 b = c := by
  let s : FreeGroup I →* ExtGroup ρ c hc := FreeGroup.lift (fun i => ⟨0, FreeGroup.of i⟩)
  let proj : ExtGroup ρ c hc →* FreeGroup I :=
    { toFun := ExtGroup.grp
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hproj : proj.comp s = MonoidHom.id (FreeGroup I) := by
    apply FreeGroup.ext_hom
    intro i
    change (s (FreeGroup.of i)).grp = FreeGroup.of i
    simp [s]
  have hs_grp : ∀ x : FreeGroup I, (s x).grp = x := fun x =>
    congrFun (congrArg DFunLike.coe hproj) x
  refine ⟨fun g => (s (g 0)).val, ?_⟩
  ext g
  have hg : g = ![g 0, g 1] := by ext j; fin_cases j <;> rfl
  rw [hg, cochainDiff_apply, Fin.sum_univ_one]
  have hs0 : (fun j : Fin 1 => (![g 0, g 1] : Fin 2 → FreeGroup I) j.succ) = ![g 1] := by
    ext j; fin_cases j; rfl
  have hs1 : faceMul (0 : Fin 1) ![g 0, g 1] = ![g 0 * g 1] := by
    ext j; fin_cases j; simp [faceMul]
  have hs2 : (fun j : Fin 1 => (![g 0, g 1] : Fin 2 → FreeGroup I) j.castSucc) = ![g 0] := by
    ext j; fin_cases j; rfl
  rw [hs0, hs1, hs2]
  simp only [Matrix.cons_val_zero, Fin.val_zero, Nat.zero_add, pow_one, neg_one_smul,
    show (1 : ℕ) + 1 = 2 by rfl, show (-1 : k) ^ 2 = 1 by norm_num, one_smul]
  have hmul : (s (g 0 * g 1)).val =
      (s (g 0)).val + ρ (g 0) (s (g 1)).val - c ![g 0, g 1] := by
    have h := congrArg ExtGroup.val (s.map_mul (g 0) (g 1))
    change (s (g 0 * g 1)).val = (s (g 0)).val + ρ (s (g 0)).grp (s (g 1)).val -
      c ![(s (g 0)).grp, (s (g 1)).grp] at h
    simpa [hs_grp] using h
  rw [hmul]
  abel

lemma freeGroup_H2_alg_zero_fd {k I V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k (FreeGroup I) V)
    (c : Cochain (FreeGroup I) V 2) (hcalg : c ∈ AlgCochain k (FreeGroup I) V 2)
    (hc : cochainDiff ρ 2 c = 0) :
    ∃ b : Cochain (FreeGroup I) V 1,
      b ∈ AlgCochain k (FreeGroup I) V 1 ∧ cochainDiff ρ 1 b = c := by
  obtain ⟨b, hb⟩ := freeGroup_H2_zero ρ c hc
  refine ⟨b, ?_, hb⟩
  have hrel : ∀ x y : FreeGroup I, b ![x * y] = ρ x (b ![y]) + b ![x] - c ![x, y] := by
    intro x y
    have h := congrFun hb ![x, y]
    rw [cochainDiff_apply, Fin.sum_univ_one] at h
    have hs0 : (fun j : Fin 1 => (![x, y] : Fin 2 → FreeGroup I) j.succ) = ![y] := by
      ext j; fin_cases j; rfl
    have hs1 : faceMul (0 : Fin 1) ![x, y] = ![x * y] := by
      ext j; fin_cases j; simp [faceMul]
    have hs2 : (fun j : Fin 1 => (![x, y] : Fin 2 → FreeGroup I) j.castSucc) = ![x] := by
      ext j; fin_cases j; rfl
    rw [hs0, hs1, hs2] at h
    simp only [Matrix.cons_val_zero, Fin.val_zero, Nat.zero_add, pow_one, neg_one_smul,
      show (1 : ℕ) + 1 = 2 by rfl, show (-1 : k) ^ 2 = 1 by norm_num, one_smul] at h
    have hsub : b ![x * y] - (ρ x (b ![y]) + b ![x] - c ![x, y]) = 0 := by
      rw [← h]; abel
    exact sub_eq_zero.mp hsub
  have hc_slice : ∀ (ℓ : V →ₗ[k] k),
      ∃ U : Submodule k (FreeGroup I → k), FiniteDimensional k U ∧
        ∀ y : FreeGroup I, (fun x => ℓ (c ![x, y])) ∈ U := by
    intro ℓ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hcalg
    · rintro _ ⟨f, v, hf, rfl⟩
      let U := Submodule.span k ({f 0} : Set (FreeGroup I → k))
      have : FiniteDimensional k U := FiniteDimensional.span_of_finite k (Set.finite_singleton _)
      refine ⟨U, inferInstance, fun y => ?_⟩
      have hEq : (fun x => ℓ ((∏ i : Fin 2, f i (![x, y] i)) • v)) =
          (f 1 y * ℓ v) • f 0 := by
        ext x
        simp [Fin.prod_univ_two, map_smul, mul_comm, mul_assoc]
      rw [hEq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · refine ⟨⊥, inferInstance, fun y => ?_⟩
      have h0 : (fun x : FreeGroup I => ℓ ((0 : Cochain (FreeGroup I) V 2) ![x, y])) = 0 := by
        ext _; simp
      rw [h0]
      exact Submodule.zero_mem _
    · rintro c₁ c₂ _ _ ⟨U₁, hU₁, hm₁⟩ ⟨U₂, hU₂, hm₂⟩
      have := hU₁; have := hU₂
      refine ⟨U₁ ⊔ U₂, inferInstance, fun y => ?_⟩
      have hEq : (fun x => ℓ ((c₁ + c₂) ![x, y])) =
          (fun x => ℓ (c₁ ![x, y])) + (fun x => ℓ (c₂ ![x, y])) := by
        ext x; simp [map_add]
      rw [hEq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (hm₁ y)) (Submodule.mem_sup_right (hm₂ y))
    · rintro a c₁ _ ⟨U₁, hU₁, hm₁⟩
      have := hU₁
      refine ⟨U₁, inferInstance, fun y => ?_⟩
      have hEq : (fun x => ℓ ((a • c₁) ![x, y])) = a • (fun x => ℓ (c₁ ![x, y])) := by
        ext x; simp [map_smul]
      rw [hEq]
      exact Submodule.smul_mem _ _ (hm₁ y)
  let d := Module.finrank k V
  let B : Module.Basis (Fin d) k V := Module.finBasis k V
  let hfun : Fin d → FreeGroup I → k := fun l x => B.repr (b ![x]) l
  have hb_eq : b = ∑ l : Fin d, (fun g : Fin 1 → FreeGroup I =>
      (∏ i : Fin 1, hfun l (g i)) • B l) := by
    ext g
    have hg : g = ![g 0] := by ext j; fin_cases j; rfl
    rw [hg]
    simp [hfun]
  rw [hb_eq]
  refine Submodule.sum_mem _ (fun l _ => algCochain_mem_of_gen (fun _ => hfun l) (B l) ?_)
  intro _
  let ℓ : V →ₗ[k] k := (Finsupp.lapply l).comp B.repr.toLinearMap
  obtain ⟨U, hU, hUmem⟩ := hc_slice ℓ
  have : FiniteDimensional k U := hU
  let Φ : V →ₗ[k] (FreeGroup I → k) :=
    { toFun := fun w x => ℓ (ρ x w)
      map_add' := fun _ _ => by ext x; simp [map_add]
      map_smul' := fun _ _ => by ext x; simp [map_smul] }
  have : FiniteDimensional k (LinearMap.range Φ) := Module.Finite.range Φ
  have : FiniteDimensional k (Submodule.span k ({hfun l} : Set (FreeGroup I → k))) :=
    FiniteDimensional.span_of_finite k (Set.finite_singleton _)
  let W := LinearMap.range Φ ⊔ Submodule.span k ({hfun l} : Set (FreeGroup I → k)) ⊔ U
  have : FiniteDimensional k W := inferInstance
  refine isRepFun_of_le W ?_
  intro y
  have hEq : rightTranslate y (hfun l) =
      Φ (b ![y]) + hfun l - (fun x => ℓ (c ![x, y])) := by
    ext x
    simp [rightTranslate, hfun, hrel x y, ℓ, Φ, map_add, map_sub]
  rw [hEq]
  refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left ⟨b ![y], rfl⟩)
  · exact Submodule.mem_sup_left
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
  · exact Submodule.mem_sup_right (hUmem y)

lemma algCochain_exists_fd_submodule {k G M : Type*} [Field k] [Group G]
    [AddCommGroup M] [Module k M] {ρ : Representation k G M} (hlf : IsLocallyFinite k ρ)
    {n : ℕ} {c : Cochain G M n} (hc : c ∈ AlgCochain k G M n) :
    ∃ (W : Submodule k M), FiniteDimensional k W ∧ (∀ (g : G) (w : W), ρ g (w : M) ∈ W) ∧
      ∃ cW : Cochain G W n, cW ∈ AlgCochain k G W n ∧ ∀ g, (cW g : M) = c g := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨f, v, hf, rfl⟩
    let W := Submodule.span k (Set.range (fun g : G => ρ g v))
    have : FiniteDimensional k W := hlf v
    have hWinv : ∀ (g : G) (w : W), ρ g (w : M) ∈ W := by
      intro g w
      refine Submodule.span_induction ?_ ?_ ?_ ?_ w.2
      · rintro _ ⟨h, rfl⟩
        have : ρ g (ρ h v) = ρ (g * h) v := by rw [map_mul]; rfl
        rw [this]; exact Submodule.subset_span ⟨g * h, rfl⟩
      · simp [W.zero_mem]
      · intro x y _ _ hx hy; rw [map_add]; exact W.add_mem hx hy
      · intro a x _ hx; rw [map_smul]; exact W.smul_mem a hx
    have hv_mem : v ∈ W := Submodule.subset_span ⟨(1 : G), by simp⟩
    let vW : W := ⟨v, hv_mem⟩
    exact ⟨W, inferInstance, hWinv,
      fun g => (∏ i : Fin n, f i (g i)) • vW,
      algCochain_mem_of_gen f vW hf, fun _ => rfl⟩
  · refine ⟨⊥, inferInstance, fun g w => ?_, 0, (AlgCochain k G _ n).zero_mem, fun _ => rfl⟩
    have hw : (w : M) = 0 := (Submodule.mem_bot k).mp w.2
    rw [hw, map_zero]
    exact Submodule.zero_mem _
  · rintro c₁ c₂ _ _ ⟨W₁, hW₁, hi₁, cw₁, hcw₁, heq₁⟩ ⟨W₂, hW₂, hi₂, cw₂, hcw₂, heq₂⟩
    have := hW₁; have := hW₂
    have hinv : ∀ (g : G) (w : (W₁ ⊔ W₂ : Submodule k M)), ρ g (w : M) ∈ W₁ ⊔ W₂ := by
      intro g w
      obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ := Submodule.mem_sup.mp w.2
      rw [← hsum, map_add]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (hi₁ g ⟨w₁, hw₁⟩))
        (Submodule.mem_sup_right (hi₂ g ⟨w₂, hw₂⟩))
    let ι₁ : W₁ →ₗ[k] (W₁ ⊔ W₂ : Submodule k M) := Submodule.inclusion le_sup_left
    let ι₂ : W₂ →ₗ[k] (W₁ ⊔ W₂ : Submodule k M) := Submodule.inclusion le_sup_right
    refine ⟨W₁ ⊔ W₂, inferInstance, hinv,
      (fun g => ι₁ (cw₁ g)) + (fun g => ι₂ (cw₂ g)),
      (AlgCochain k G _ n).add_mem (algCochain_map_linear ι₁ hcw₁)
        (algCochain_map_linear ι₂ hcw₂),
      fun g => by simp [ι₁, ι₂, heq₁, heq₂]⟩
  · rintro a c₁ _ ⟨W₁, hW₁, hi₁, cw₁, hcw₁, heq₁⟩
    exact ⟨W₁, hW₁, hi₁, a • cw₁, (AlgCochain k G _ n).smul_mem a hcw₁,
      fun g => by simp [heq₁]⟩

lemma freeGroup_H2_alg_zero_lf {k I M : Type*} [Field k] [AddCommGroup M] [Module k M]
    {ρ : Representation k (FreeGroup I) M} (hlf : IsLocallyFinite k ρ)
    (c : Cochain (FreeGroup I) M 2) (hcalg : c ∈ AlgCochain k (FreeGroup I) M 2)
    (hc : cochainDiff ρ 2 c = 0) :
    ∃ b : Cochain (FreeGroup I) M 1,
      b ∈ AlgCochain k (FreeGroup I) M 1 ∧ cochainDiff ρ 1 b = c := by
  obtain ⟨W, hW, hWinv, cW, hcWalg, hcWeq⟩ := algCochain_exists_fd_submodule hlf hcalg
  have : FiniteDimensional k W := hW
  let ρW : Representation k (FreeGroup I) W :=
    { toFun := fun g =>
        { toFun := fun w => ⟨ρ g w, hWinv g w⟩
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
      map_one' := by ext w; simp
      map_mul' := fun _ _ => by ext w; simp [map_mul] }
  have hcW : cochainDiff ρW 2 cW = 0 := by
    ext g
    have h := congrFun hc g
    simpa [cochainDiff_apply, ρW, hcWeq] using h
  obtain ⟨bW, hbWalg, hbW⟩ := freeGroup_H2_alg_zero_fd ρW cW hcWalg hcW
  refine ⟨fun g => (bW g : M), algCochain_map_linear W.subtype hbWalg, ?_⟩
  ext g
  have h := congrArg (fun u : W => (u : M)) (congrFun hbW g)
  simpa [cochainDiff_apply, ρW, hcWeq] using h

def coindRep (k G M : Type*) [Field k] [Group G] [AddCommGroup M] [Module k M] :
    Representation k G (G → M) where
  toFun g :=
    { toFun := fun φ h => φ (h * g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext φ h; simp
  map_mul' g₁ g₂ := by ext φ h; simp [mul_assoc]

def coindHomotopy {G M : Type*} [Group G] {n : ℕ} (c : Cochain G (G → M) (n + 1)) :
    Cochain G (G → M) n :=
  fun g h => c (Fin.cons h g) 1

lemma coindHomotopy_spec {k G M : Type*} [Field k] [Group G] [AddCommGroup M] [Module k M]
    {n : ℕ} (c : Cochain G (G → M) (n + 1)) :
    cochainDiff (coindRep k G M) n (coindHomotopy c) +
      coindHomotopy (cochainDiff (coindRep k G M) (n + 1) c) = c := by
  ext g h
  simp only [Pi.add_apply, coindHomotopy, cochainDiff_eq_sum_faceAction, Finset.sum_apply,
    Pi.smul_apply]
  rw [Fin.sum_univ_succ (n := n + 2)]
  have h0 : faceAction (coindRep k G M) (0 : Fin (n + 3)) c (Fin.cons h g) 1 = c g h := by
    simp [faceAction, coindRep]
  have hsucc : ∀ i : Fin (n + 2),
      faceAction (coindRep k G M) i.succ c (Fin.cons h g) 1 =
        faceAction (coindRep k G M) i (coindHomotopy c) g h := by
    intro i
    unfold faceAction
    by_cases hi0 : i.val = 0
    · simp only [Fin.val_succ, hi0, Nat.zero_add, Nat.one_ne_zero, ↓reduceDIte,
        Nat.lt_add_left_iff_pos, Nat.zero_lt_succ, Nat.sub_self, coindRep]
      congr 1
      ext j
      refine Fin.cases ?_ ?_ j
      · simp [faceMul]
      · intro l; simp [faceMul]
    · by_cases hi1 : i.val < n + 1
      · have hi2 : i.val + 1 < n + 2 := by omega
        simp only [Fin.val_succ, hi0, hi1, hi2, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, coindHomotopy]
        let a : Fin n := ⟨i.val - 1, by omega⟩
        have ha_sc : (⟨i.val + 1 - 1, by omega⟩ : Fin (n + 1)) = a.succ := by
          apply Fin.ext; simp [a]; omega
        rw [ha_sc]
        congr 1
        ext j
        refine Fin.cases ?_ ?_ j
        · dsimp only [faceMul]
          simp
        · intro l
          have hcomm := congrFun (faceMul_succ_comm a (Fin.cons h g)) l
          simpa using hcomm.symm
      · have hi2 : ¬ i.val + 1 < n + 2 := by omega
        simp only [Fin.val_succ, hi0, hi1, hi2, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, coindHomotopy]
        congr 1
        ext j
        refine Fin.cases ?_ ?_ j
        · simp
        · intro l; simp
  simp only [Fin.val_zero, pow_zero, one_smul, h0, Fin.val_succ, hsucc, pow_succ, mul_neg_one,
    neg_smul, Finset.sum_neg_distrib]
  abel

def AlgCoind (k G M : Type*) [Field k] [Group G] [AddCommGroup M] [Module k M] :
    Submodule k (G → M) :=
  Submodule.span k {φ : G → M | ∃ (f : G → k) (m : M), IsRepFun k f ∧ φ = fun h => f h • m}

lemma coindRep_mem_algCoind {k G M : Type*} [Field k] [Group G] [AddCommGroup M] [Module k M]
    (g : G) {φ : G → M} (hφ : φ ∈ AlgCoind k G M) :
    coindRep k G M g φ ∈ AlgCoind k G M := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨f, m, hf, rfl⟩
    exact Submodule.subset_span ⟨rightTranslate g f, m, isRepFun_rightTranslate hf g, rfl⟩
  · simp [(AlgCoind k G M).zero_mem]
  · intro x y _ _ hx hy; rw [map_add]; exact (AlgCoind k G M).add_mem hx hy
  · intro a x _ hx; rw [map_smul]; exact (AlgCoind k G M).smul_mem a hx

def algCoindRep (k G M : Type*) [Field k] [Group G] [AddCommGroup M] [Module k M] :
    Representation k G (AlgCoind k G M) where
  toFun g :=
    { toFun := fun φ => ⟨coindRep k G M g φ, coindRep_mem_algCoind g φ.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  map_one' := by ext φ h; simp [coindRep]
  map_mul' _ _ := by ext φ h; simp [coindRep, mul_assoc]

lemma algCoindRep_isLocallyFinite (k G M : Type*) [Field k] [Group G]
    [AddCommGroup M] [Module k M] :
    IsLocallyFinite k (algCoindRep k G M) := by
  intro φ
  suffices h :
      FiniteDimensional k (Submodule.span k (Set.range (fun g : G => coindRep k G M g φ))) by
    let p := Submodule.span k (Set.range (fun g : G => algCoindRep k G M g φ))
    let q := Submodule.span k (Set.range (fun g : G => coindRep k G M g φ))
    have hmap : ∀ x ∈ p, (AlgCoind k G M).subtype x ∈ q := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨g, rfl⟩; exact Submodule.subset_span ⟨g, rfl⟩
      · simp
      · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
      · intro r a _ ha; exact Submodule.smul_mem _ r ha
    let f : p →ₗ[k] q :=
      { toFun := fun x => ⟨(x.1 : G → M), hmap x.1 x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine Module.Finite.of_injective f ?_
    intro x y hxy
    have hval : (f x : G → M) = (f y : G → M) := congrArg Subtype.val hxy
    exact Subtype.ext (Subtype.ext hval)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ φ.2
  · rintro _ ⟨f, m, hf, rfl⟩
    let W := Submodule.span k (Set.range (fun g : G => rightTranslate g f))
    have : FiniteDimensional k W := hf
    let Φ : W →ₗ[k] (G → M) :=
      { toFun := fun ψ h => (ψ : G → k) h • m
        map_add' := fun _ _ => by ext h; simp [add_smul]
        map_smul' := fun _ _ => by ext h; simp [smul_smul] }
    have : FiniteDimensional k (LinearMap.range Φ) := Module.Finite.range Φ
    refine finiteDimensional_of_le (W := LinearMap.range Φ) ?_
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact ⟨⟨rightTranslate g f, Submodule.subset_span ⟨g, rfl⟩⟩, rfl⟩
  · have : Submodule.span k (Set.range (fun g : G => coindRep k G M g 0)) = ⊥ := by simp
    rw [this]; infer_instance
  · intro x y _ _ hx hy
    have := hx; have := hy
    refine finiteDimensional_of_le (W :=
      Submodule.span k (Set.range (fun g : G => coindRep k G M g x)) ⊔
      Submodule.span k (Set.range (fun g : G => coindRep k G M g y))) ?_
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    dsimp only
    rw [map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨g, rfl⟩))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨g, rfl⟩))
  · intro a x _ hx
    have := hx
    refine finiteDimensional_of_le (W :=
      Submodule.span k (Set.range (fun g : G => coindRep k G M g x))) ?_
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    dsimp only
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

lemma coindHomotopy_mem_algCochain {k G M : Type*} [Field k] [Group G]
    [AddCommGroup M] [Module k M] {n : ℕ} {c : Cochain G (AlgCoind k G M) (n + 1)}
    (hc : c ∈ AlgCochain k G (AlgCoind k G M) (n + 1)) :
    ∃ b : Cochain G (AlgCoind k G M) n,
      b ∈ AlgCochain k G (AlgCoind k G M) n ∧
      (fun g => (b g : G → M)) = coindHomotopy (fun g => (c g : G → M)) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨f, φ, hf, rfl⟩
    let ψ : AlgCoind k G M :=
      ⟨fun h => f 0 h • (φ : G → M) 1,
        Submodule.subset_span ⟨f 0, (φ : G → M) 1, hf 0, rfl⟩⟩
    refine ⟨fun g => (∏ i : Fin n, f i.succ (g i)) • ψ,
      algCochain_mem_of_gen (fun i => f i.succ) ψ (fun i => hf i.succ), ?_⟩
    ext g h
    simp [coindHomotopy, ψ, Fin.prod_univ_succ, smul_smul, mul_comm]
  · exact ⟨0, (AlgCochain k G _ n).zero_mem, by ext g h; rfl⟩
  · rintro c₁ c₂ _ _ ⟨b₁, hb₁, heq₁⟩ ⟨b₂, hb₂, heq₂⟩
    refine ⟨b₁ + b₂, (AlgCochain k G _ n).add_mem hb₁ hb₂, ?_⟩
    ext g h
    have h1 := congrFun (congrFun heq₁ g) h
    have h2 := congrFun (congrFun heq₂ g) h
    simp [coindHomotopy, h1, h2]
  · rintro a c₁ _ ⟨b₁, hb₁, heq₁⟩
    refine ⟨a • b₁, (AlgCochain k G _ n).smul_mem a hb₁, ?_⟩
    ext g h
    have h1 := congrFun (congrFun heq₁ g) h
    simp [coindHomotopy, h1]

lemma cochainDiff_map_equivariant {k G M₁ M₂ : Type*} [Field k] [Group G]
    [AddCommGroup M₁] [Module k M₁] [AddCommGroup M₂] [Module k M₂]
    {ρ₁ : Representation k G M₁} {ρ₂ : Representation k G M₂}
    (L : M₁ →ₗ[k] M₂) (hL : ∀ (g : G) (m : M₁), L (ρ₁ g m) = ρ₂ g (L m))
    (n : ℕ) (c : Cochain G M₁ n) :
    cochainDiff ρ₂ n (fun g => L (c g)) = fun g => L (cochainDiff ρ₁ n c g) := by
  ext g
  simp [cochainDiff_apply, map_add, map_sum, map_smul, hL]

lemma freeGroup_Hn_zero {k I : Type} [Field k] (n : ℕ) :
    ∀ (M : Type) [AddCommGroup M] [Module k M] (ρ : Representation k (FreeGroup I) M)
      (c : Cochain (FreeGroup I) M (n + 2)),
      cochainDiff ρ (n + 2) c = 0 →
      ∃ b : Cochain (FreeGroup I) M (n + 1), cochainDiff ρ (n + 1) b = c := by
  induction n with
  | zero =>
    intro M _ _ ρ c hc
    exact freeGroup_H2_zero ρ c hc
  | succ n ih =>
    intro M _ _ ρ c hc
    let ι : M →ₗ[k] (FreeGroup I → M) :=
      { toFun := fun m h => ρ h m
        map_add' := fun _ _ => by ext h; simp [map_add]
        map_smul' := fun _ _ => by ext h; simp [map_smul] }
    have hι_eq : ∀ g m, ι (ρ g m) = coindRep k (FreeGroup I) M g (ι m) := by
      intro g m; ext h; simp [ι, coindRep, map_mul]
    have hι_inj : Function.Injective ι := by
      intro m₁ m₂ heq
      have h := congrFun heq 1
      simpa [ι] using h
    let Q := (FreeGroup I → M) ⧸ LinearMap.range ι
    let q : (FreeGroup I → M) →ₗ[k] Q := Submodule.mkQ (LinearMap.range ι)
    have hrange_inv : ∀ g φ, φ ∈ LinearMap.range ι →
        coindRep k (FreeGroup I) M g φ ∈ LinearMap.range ι := by
      rintro g _ ⟨m, rfl⟩
      exact ⟨ρ g m, hι_eq g m⟩
    let ρQ : Representation k (FreeGroup I) Q :=
      { toFun := fun g =>
          Submodule.mapQ (LinearMap.range ι) (LinearMap.range ι)
            (coindRep k (FreeGroup I) M g) (fun φ hφ => hrange_inv g φ hφ)
        map_one' := by
          apply Submodule.linearMap_qext
          ext φ; simp [coindRep]
        map_mul' := fun g₁ g₂ => by
          apply Submodule.linearMap_qext
          ext φ; simp [coindRep, mul_assoc] }
    have hq_eq : ∀ g φ, q (coindRep k (FreeGroup I) M g φ) = ρQ g (q φ) := fun _ _ => rfl
    let ιc : Cochain (FreeGroup I) (FreeGroup I → M) (n + 3) := fun g => ι (c g)
    have hιc : cochainDiff (coindRep k (FreeGroup I) M) (n + 3) ιc = 0 := by
      rw [cochainDiff_map_equivariant ι hι_eq, hc]; ext g; simp
    let b := coindHomotopy ιc
    have hb : cochainDiff (coindRep k (FreeGroup I) M) (n + 2) b = ιc := by
      have h := coindHomotopy_spec (k := k) ιc
      rw [hιc] at h
      have h0 : coindHomotopy (0 : Cochain (FreeGroup I) (FreeGroup I → M) (n + 4)) = 0 := rfl
      simpa [h0] using h
    have hqb : cochainDiff ρQ (n + 2) (fun g => q (b g)) = 0 := by
      rw [cochainDiff_map_equivariant q hq_eq, hb]
      ext g
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨c g, rfl⟩
    obtain ⟨uQ, huQ⟩ := ih Q ρQ (fun g => q (b g)) hqb
    let u : Cochain (FreeGroup I) (FreeGroup I → M) (n + 1) := fun g => Quotient.out (uQ g)
    have hqu : (fun g => q (u g)) = uQ := by
      ext g; exact Quotient.out_eq (uQ g)
    let b' := b - cochainDiff (coindRep k (FreeGroup I) M) (n + 1) u
    have hqb' : ∀ g, q (b' g) = 0 := by
      intro g
      have h1 : q (b' g) = q (b g) - q (cochainDiff (coindRep k (FreeGroup I) M) (n + 1) u g) :=
        map_sub q _ _
      have h2 := congrFun (cochainDiff_map_equivariant q hq_eq (n + 1) u) g
      rw [hqu, huQ] at h2
      rw [h1, ← h2, sub_self]
    have hb'_mem : ∀ g, b' g ∈ LinearMap.range ι := fun g =>
      (Submodule.Quotient.mk_eq_zero _).mp (hqb' g)
    choose a ha using hb'_mem
    refine ⟨a, ?_⟩
    ext g
    apply hι_inj
    have h1 := congrFun (cochainDiff_map_equivariant ι hι_eq (n + 2) a) g
    have ha_eq : (fun h => ι (a h)) = b' := funext ha
    rw [ha_eq] at h1
    change cochainDiff (coindRep k (FreeGroup I) M) (n + 2) b' g =
      ι (cochainDiff ρ (n + 2) a g) at h1
    rw [← h1]
    simp only [b', map_sub, cochainDiff_comp, sub_zero, hb, ιc]

lemma freeGroup_Hn_alg_zero {k I : Type} [Field k] (n : ℕ) :
    ∀ (M : Type) [AddCommGroup M] [Module k M] {ρ : Representation k (FreeGroup I) M},
      IsLocallyFinite k ρ →
      ∀ c : Cochain (FreeGroup I) M (n + 2),
        c ∈ AlgCochain k (FreeGroup I) M (n + 2) →
        cochainDiff ρ (n + 2) c = 0 →
        ∃ b : Cochain (FreeGroup I) M (n + 1),
          b ∈ AlgCochain k (FreeGroup I) M (n + 1) ∧ cochainDiff ρ (n + 1) b = c := by
  induction n with
  | zero =>
    intro M _ _ ρ hlf c hcalg hc
    exact freeGroup_H2_alg_zero_lf hlf c hcalg hc
  | succ n ih =>
    intro M _ _ ρ hlf c hcalg hc
    have hι_mem : ∀ m : M, (fun h : FreeGroup I => ρ h m) ∈ AlgCoind k (FreeGroup I) M := by
      intro m
      let W := Submodule.span k (Set.range (fun g : FreeGroup I => ρ g m))
      have : FiniteDimensional k W := hlf m
      have hWinv : ∀ (g : FreeGroup I) (w : W), ρ g (w : M) ∈ W := by
        intro g w
        refine Submodule.span_induction ?_ ?_ ?_ ?_ w.2
        · rintro _ ⟨h, rfl⟩
          have : ρ g (ρ h m) = ρ (g * h) m := by rw [map_mul]; rfl
          rw [this]; exact Submodule.subset_span ⟨g * h, rfl⟩
        · simp [W.zero_mem]
        · intro x y _ _ hx hy; rw [map_add]; exact W.add_mem hx hy
        · intro a x _ hx; rw [map_smul]; exact W.smul_mem a hx
      let ρW : Representation k (FreeGroup I) W :=
        { toFun := fun g =>
            { toFun := fun w => ⟨ρ g w, hWinv g w⟩
              map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
              map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
          map_one' := by ext w; simp
          map_mul' := fun _ _ => by ext w; simp [map_mul] }
      let d := Module.finrank k W
      let B : Module.Basis (Fin d) k W := Module.finBasis k W
      have hm_mem : m ∈ W := Submodule.subset_span ⟨(1 : FreeGroup I), by simp⟩
      let mW : W := ⟨m, hm_mem⟩
      have hEq : (fun h => ρ h m) =
          ∑ l : Fin d, (fun h => (B.repr (ρW h mW) l) • (B l : M)) := by
        ext h
        have h1 := congrArg (fun u : W => (u : M)) (B.sum_repr (ρW h mW))
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at h1
        rw [Finset.sum_apply]
        exact h1.symm
      rw [hEq]
      refine Submodule.sum_mem _ (fun l _ => Submodule.subset_span
        ⟨fun h => B.repr (ρW h mW) l, (B l : M),
          isRepFun_matrixCoeff ρW mW ((Finsupp.lapply l).comp B.repr.toLinearMap), rfl⟩)
    let ι : M →ₗ[k] AlgCoind k (FreeGroup I) M :=
      { toFun := fun m => ⟨fun h => ρ h m, hι_mem m⟩
        map_add' := fun _ _ => Subtype.ext (by ext h; simp [map_add])
        map_smul' := fun _ _ => Subtype.ext (by ext h; simp [map_smul]) }
    have hι_eq : ∀ g m, ι (ρ g m) = algCoindRep k (FreeGroup I) M g (ι m) := by
      intro g m; apply Subtype.ext; ext h; simp [ι, algCoindRep, coindRep, map_mul]
    have hι_inj : Function.Injective ι := by
      intro m₁ m₂ heq
      have h := congrFun (congrArg Subtype.val heq) 1
      simpa [ι] using h
    let Q := AlgCoind k (FreeGroup I) M ⧸ LinearMap.range ι
    let q : AlgCoind k (FreeGroup I) M →ₗ[k] Q := Submodule.mkQ (LinearMap.range ι)
    have hrange_inv : ∀ g φ, φ ∈ LinearMap.range ι →
        algCoindRep k (FreeGroup I) M g φ ∈ LinearMap.range ι := by
      rintro g _ ⟨m, rfl⟩
      exact ⟨ρ g m, hι_eq g m⟩
    let ρQ : Representation k (FreeGroup I) Q :=
      { toFun := fun g =>
          Submodule.mapQ (LinearMap.range ι) (LinearMap.range ι)
            (algCoindRep k (FreeGroup I) M g) (fun φ hφ => hrange_inv g φ hφ)
        map_one' := by
          apply Submodule.linearMap_qext; ext φ; simp [algCoindRep, coindRep]
        map_mul' := fun g₁ g₂ => by
          apply Submodule.linearMap_qext; ext φ; simp [algCoindRep, coindRep, mul_assoc] }
    have hq_eq : ∀ g φ, q (algCoindRep k (FreeGroup I) M g φ) = ρQ g (q φ) := fun _ _ => rfl
    have hlfQ : IsLocallyFinite k ρQ := by
      intro x
      obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ x
      have : FiniteDimensional k
          (Submodule.span k (Set.range (fun g => algCoindRep k (FreeGroup I) M g φ))) :=
        algCoindRep_isLocallyFinite k (FreeGroup I) M φ
      have hmap : Submodule.span k (Set.range (fun g => ρQ g (q φ))) =
          (Submodule.span k (Set.range (fun g => algCoindRep k (FreeGroup I) M g φ))).map q := by
        rw [Submodule.map_span, ← Set.range_comp]
        rfl
      rw [hmap]
      exact Module.Finite.map _ q
    let ιc : Cochain (FreeGroup I) (AlgCoind k (FreeGroup I) M) (n + 3) := fun g => ι (c g)
    have hιc_alg : ιc ∈ AlgCochain k (FreeGroup I) (AlgCoind k (FreeGroup I) M) (n + 3) :=
      algCochain_map_linear ι hcalg
    have hιc : cochainDiff (algCoindRep k (FreeGroup I) M) (n + 3) ιc = 0 := by
      rw [cochainDiff_map_equivariant ι hι_eq, hc]; ext g; simp
    obtain ⟨b, hb_alg, hb_val⟩ := coindHomotopy_mem_algCochain hιc_alg
    have hb : cochainDiff (algCoindRep k (FreeGroup I) M) (n + 2) b = ιc := by
      funext g
      apply Subtype.ext
      have hspec := congrFun (coindHomotopy_spec (k := k) (fun h => (ιc h : FreeGroup I → M))) g
      have h1 :
          (cochainDiff (algCoindRep k (FreeGroup I) M) (n + 2) b g : FreeGroup I → M) =
          cochainDiff (coindRep k (FreeGroup I) M) (n + 2)
            (fun h => (b h : FreeGroup I → M)) g := by
        simp [cochainDiff_apply, algCoindRep]
      have h2 : cochainDiff (coindRep k (FreeGroup I) M) (n + 3)
          (fun h => (ιc h : FreeGroup I → M)) = 0 := by
        funext h
        have hh := congrArg Subtype.val (congrFun hιc h)
        simpa [cochainDiff_apply, algCoindRep] using hh
      rw [h1, hb_val]
      rw [h2] at hspec
      have h0 : coindHomotopy (0 : Cochain (FreeGroup I) (FreeGroup I → M) (n + 4)) = 0 := rfl
      simpa [h0] using hspec
    have hqb_alg : (fun g => q (b g)) ∈ AlgCochain k (FreeGroup I) Q (n + 2) :=
      algCochain_map_linear q hb_alg
    have hqb : cochainDiff ρQ (n + 2) (fun g => q (b g)) = 0 := by
      rw [cochainDiff_map_equivariant q hq_eq, hb]
      ext g
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨c g, rfl⟩
    obtain ⟨uQ, huQ_alg, huQ⟩ := ih Q hlfQ (fun g => q (b g)) hqb_alg hqb
    have hlift : ∃ u : Cochain (FreeGroup I) (AlgCoind k (FreeGroup I) M) (n + 1),
        u ∈ AlgCochain k (FreeGroup I) (AlgCoind k (FreeGroup I) M) (n + 1) ∧
        (fun g => q (u g)) = uQ := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ huQ_alg
      · rintro _ ⟨f, vQ, hf, rfl⟩
        obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ vQ
        refine ⟨fun g => (∏ i, f i (g i)) • v, algCochain_mem_of_gen f v hf, ?_⟩
        ext g; exact map_smul q _ _
      · exact ⟨0, (AlgCochain k _ _ _).zero_mem, by ext g; simp⟩
      · rintro x y _ _ ⟨ux, hux, hex⟩ ⟨uy, huy, hey⟩
        refine ⟨ux + uy, (AlgCochain k _ _ _).add_mem hux huy, ?_⟩
        ext g; simp [map_add, ← hex, ← hey]
      · rintro r x _ ⟨ux, hux, hex⟩
        refine ⟨r • ux, (AlgCochain k _ _ _).smul_mem r hux, ?_⟩
        ext g; simp [map_smul, ← hex]
    obtain ⟨u, hu_alg, hqu⟩ := hlift
    let b' := b - cochainDiff (algCoindRep k (FreeGroup I) M) (n + 1) u
    have hb'_alg : b' ∈ AlgCochain k (FreeGroup I) (AlgCoind k (FreeGroup I) M) (n + 2) := by
      show b - cochainDiff (algCoindRep k (FreeGroup I) M) (n + 1) u ∈
        AlgCochain k (FreeGroup I) (AlgCoind k (FreeGroup I) M) (n + 2)
      exact Submodule.sub_mem _ hb_alg
        (cochainDiff_mem_algCochain (algCoindRep_isLocallyFinite k (FreeGroup I) M) hu_alg)
    have hqb' : ∀ g, q (b' g) = 0 := by
      intro g
      have h1 : q (b' g) =
          q (b g) - q (cochainDiff (algCoindRep k (FreeGroup I) M) (n + 1) u g) := map_sub q _ _
      have h2 := congrFun (cochainDiff_map_equivariant q hq_eq (n + 1) u) g
      rw [hqu, huQ] at h2
      rw [h1, ← h2, sub_self]
    obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective ι (LinearMap.ker_eq_bot.mpr hι_inj)
    let a : Cochain (FreeGroup I) M (n + 2) := fun g => r (b' g)
    have ha_alg : a ∈ AlgCochain k (FreeGroup I) M (n + 2) := algCochain_map_linear r hb'_alg
    have ha : ∀ g, ι (a g) = b' g := by
      intro g
      obtain ⟨m, hm⟩ := (Submodule.Quotient.mk_eq_zero _).mp (hqb' g)
      have hrm : r (ι m) = m := LinearMap.congr_fun hr m
      simp [a, ← hm, hrm]
    refine ⟨a, ha_alg, ?_⟩
    ext g
    apply hι_inj
    have h1 := congrFun (cochainDiff_map_equivariant ι hι_eq (n + 2) a) g
    have ha_eq : (fun h => ι (a h)) = b' := funext ha
    rw [ha_eq] at h1
    change cochainDiff (algCoindRep k (FreeGroup I) M) (n + 2) b' g =
      ι (cochainDiff ρ (n + 2) a g) at h1
    rw [← h1]
    simp only [b', map_sub, cochainDiff_comp, sub_zero, hb, ιc]

lemma freeGroup_isAlgebraicallyGood (k : Type) [Field k] (I : Type) :
    IsAlgebraicallyGood k (FreeGroup I) := by
  intro V _ _ _ ρ n
  cases n with
  | zero =>
    constructor
    · intro x y hxy
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have hdiff : algToGroupCohomology ρ 0 (Submodule.Quotient.mk (x - y)) = 0 := by
        rw [Submodule.Quotient.mk_sub, map_sub, sub_eq_zero]; exact hxy
      change Submodule.Quotient.mk _ = (0 : GroupCohomology ρ 0) at hdiff
      rw [Submodule.Quotient.mk_eq_zero] at hdiff
      obtain ⟨z, hz⟩ := hdiff
      have hz_alg : z ∈ AlgCochain k (FreeGroup I) V 0 := by
        have hEq : z = fun g : Fin 0 → FreeGroup I =>
            (∏ i : Fin 0, (Fin.elim0 i : FreeGroup I → k) (g i)) • z Fin.elim0 := by
          ext g
          have hg : g = Fin.elim0 := funext (fun i => Fin.elim0 i)
          simp [hg]
        rw [hEq]
        exact algCochain_mem_of_gen Fin.elim0 (z Fin.elim0) (fun i => Fin.elim0 i)
      have hsub0 : Submodule.Quotient.mk (x - y) = (0 : AlgCohomology ρ 0) :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨z, hz_alg, hz⟩
      rw [Submodule.Quotient.mk_sub] at hsub0
      exact sub_eq_zero.mp hsub0
    · intro y
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have hy_coc : ∀ a b : FreeGroup I, y.1 ![a * b] = ρ a (y.1 ![b]) + y.1 ![a] := by
        intro a b
        have h := congrFun y.2 ![a, b]
        rw [cochainDiff_apply, Fin.sum_univ_one] at h
        have hs0 : (fun j : Fin 1 => (![a, b] : Fin 2 → FreeGroup I) j.succ) = ![b] := by
          ext j; fin_cases j; rfl
        have hs1 : faceMul (0 : Fin 1) ![a, b] = ![a * b] := by
          ext j; fin_cases j; simp [faceMul]
        have hs2 : (fun j : Fin 1 => (![a, b] : Fin 2 → FreeGroup I) j.castSucc) = ![a] := by
          ext j; fin_cases j; rfl
        rw [hs0, hs1, hs2] at h
        simp only [Matrix.cons_val_zero, Fin.val_zero, Nat.zero_add, pow_one, neg_one_smul,
          show (1 : ℕ) + 1 = 2 by rfl, show (-1 : k) ^ 2 = 1 by norm_num, one_smul,
          Pi.zero_apply] at h
        have hsub : y.1 ![a * b] - (ρ a (y.1 ![b]) + y.1 ![a]) = 0 := by
          have := congrArg Neg.neg h
          simp only [neg_zero] at this
          rw [← this]; abel
        exact sub_eq_zero.mp hsub
      have hy_alg : y.1 ∈ AlgCochain k (FreeGroup I) V 1 := by
        let d := Module.finrank k V
        let B : Module.Basis (Fin d) k V := Module.finBasis k V
        let hfun : Fin d → FreeGroup I → k := fun l g => B.repr (y.1 ![g]) l
        have hEq : y.1 = ∑ l : Fin d, (fun g : Fin 1 → FreeGroup I =>
            (∏ i : Fin 1, hfun l (g i)) • B l) := by
          ext g
          have hg : g = ![g 0] := by ext j; fin_cases j; rfl
          rw [hg]
          simp [hfun]
        rw [hEq]
        refine Submodule.sum_mem _ (fun l _ => algCochain_mem_of_gen (fun _ => hfun l) (B l) ?_)
        intro _
        let ℓ : V →ₗ[k] k := (Finsupp.lapply l).comp B.repr.toLinearMap
        let Φ : V →ₗ[k] (FreeGroup I → k) :=
          { toFun := fun w x => ℓ (ρ x w)
            map_add' := fun _ _ => by ext x; simp [map_add]
            map_smul' := fun _ _ => by ext x; simp [map_smul] }
        have : FiniteDimensional k (LinearMap.range Φ) := Module.Finite.range Φ
        have : FiniteDimensional k (Submodule.span k ({hfun l} : Set (FreeGroup I → k))) :=
          FiniteDimensional.span_of_finite k (Set.finite_singleton _)
        refine isRepFun_of_le (LinearMap.range Φ ⊔
            Submodule.span k ({hfun l} : Set (FreeGroup I → k))) ?_
        intro b
        have hR : rightTranslate b (hfun l) = Φ (y.1 ![b]) + hfun l := by
          ext a; simp [rightTranslate, hfun, hy_coc a b, ℓ, Φ, map_add]
        rw [hR]
        exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨y.1 ![b], rfl⟩)
          (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
      exact ⟨Submodule.Quotient.mk ⟨y.1, hy_alg, y.2⟩, rfl⟩
  | succ m =>
    have hA : ∀ x : AlgCohomology ρ (m + 1), x = 0 := by
      intro x
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [Submodule.Quotient.mk_eq_zero]
      exact freeGroup_Hn_alg_zero m V (isLocallyFinite_of_finiteDimensional ρ) x.1 x.2.1 x.2.2
    have hG : ∀ y : GroupCohomology ρ (m + 1), y = 0 := by
      intro y
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [Submodule.Quotient.mk_eq_zero]
      exact freeGroup_Hn_zero m V ρ y.1 y.2
    constructor
    · intro x₁ x₂ _; rw [hA x₁, hA x₂]
    · intro y; exact ⟨0, by rw [map_zero, hG y]⟩

/-! ### Part 4: Counterexample `G = FreeGroup ℤ ⋊ FreeGroup (Fin 2)` -/

abbrev NGrp := FreeGroup ℤ
abbrev HGrp := FreeGroup (Fin 2)

def phiH : HGrp →* Multiplicative ℤ :=
  FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ))

def phiZ (h : HGrp) : ℤ := Multiplicative.toAdd (phiH h)

lemma phiZ_mul (h₁ h₂ : HGrp) : phiZ (h₁ * h₂) = phiZ h₁ + phiZ h₂ := by
  simp [phiZ, map_mul]

lemma phiZ_one : phiZ 1 = 0 := by simp [phiZ]

lemma phiZ_of (i : Fin 2) : phiZ (FreeGroup.of i) = 1 := by simp [phiZ, phiH]

lemma phiZ_inv (h : HGrp) : phiZ h⁻¹ = - phiZ h := by simp [phiZ, map_inv]

def shiftN (r : ℤ) : MulAut NGrp :=
  FreeGroup.freeGroupCongr (Equiv.addRight r)

lemma shiftN_of (r n : ℤ) : shiftN r (FreeGroup.of n) = FreeGroup.of (n + r) := by
  simp [shiftN, FreeGroup.freeGroupCongr]

def alphaAct : HGrp →* MulAut NGrp where
  toFun h := shiftN (phiZ h)
  map_one' := by
    apply MulEquiv.ext
    intro w
    change shiftN (phiZ 1) w = w
    rw [phiZ_one]
    have hEq : (shiftN 0).toMonoidHom = MonoidHom.id NGrp := by
      apply FreeGroup.ext_hom
      intro n; simp [shiftN_of]
    exact congrFun (congrArg DFunLike.coe hEq) w
  map_mul' h₁ h₂ := by
    apply MulEquiv.ext
    have hEq : (shiftN (phiZ (h₁ * h₂))).toMonoidHom =
        ((shiftN (phiZ h₁)).toMonoidHom).comp ((shiftN (phiZ h₂)).toMonoidHom) := by
      apply FreeGroup.ext_hom
      intro n
      simp only [MulEquiv.coe_toMonoidHom, MonoidHom.coe_comp, Function.comp_apply,
        shiftN_of, phiZ_mul]
      exact congrArg FreeGroup.of (by abel)
    exact fun w => congrFun (congrArg DFunLike.coe hEq) w

abbrev GGrp := NGrp ⋊[alphaAct] HGrp

lemma shortExact_GGrp :
    IsShortExact (SemidirectProduct.inl : NGrp →* GGrp)
      (SemidirectProduct.rightHom : GGrp →* HGrp) := by
  refine ⟨SemidirectProduct.inl_injective, ?_, ?_⟩
  · intro h; exact ⟨SemidirectProduct.inr h, rfl⟩
  · ext ⟨w, h⟩
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker, SemidirectProduct.rightHom_eq_right]
    constructor
    · rintro ⟨u, hu⟩
      have := congrArg SemidirectProduct.right hu
      simpa using this.symm
    · intro hh
      subst hh
      exact ⟨w, rfl⟩

def abN : NGrp →* Multiplicative (ℤ →₀ ℤ) :=
  FreeGroup.lift (fun n => Multiplicative.ofAdd (Finsupp.single n (1 : ℤ)))

def abZ (w : NGrp) : ℤ →₀ ℤ := Multiplicative.toAdd (abN w)

lemma abZ_mul (w₁ w₂ : NGrp) : abZ (w₁ * w₂) = abZ w₁ + abZ w₂ := by
  simp [abZ, map_mul]

lemma abZ_of (n : ℤ) : abZ (FreeGroup.of n) = Finsupp.single n 1 := by
  simp [abZ, abN]

def shiftFinsupp (r : ℤ) (a : ℤ →₀ ℤ) : ℤ →₀ ℤ :=
  a.mapDomain (fun n => n + r)

lemma shiftFinsupp_apply (r : ℤ) (a : ℤ →₀ ℤ) (n : ℤ) :
    shiftFinsupp r a n = a (n - r) := by
  unfold shiftFinsupp
  have heq : (fun m : ℤ => m + r) = Equiv.addRight r := rfl
  rw [heq, Finsupp.mapDomain_equiv_apply]
  rfl

lemma shiftFinsupp_add (r : ℤ) (a b : ℤ →₀ ℤ) :
    shiftFinsupp r (a + b) = shiftFinsupp r a + shiftFinsupp r b :=
  Finsupp.mapDomain_add

lemma shiftFinsupp_zero (a : ℤ →₀ ℤ) : shiftFinsupp 0 a = a := by
  ext n; simp [shiftFinsupp_apply]

lemma shiftFinsupp_comp (r₁ r₂ : ℤ) (a : ℤ →₀ ℤ) :
    shiftFinsupp r₁ (shiftFinsupp r₂ a) = shiftFinsupp (r₁ + r₂) a := by
  ext n; simp [shiftFinsupp_apply, sub_sub]

lemma shiftFinsupp_single (r n v : ℤ) :
    shiftFinsupp r (Finsupp.single n v) = Finsupp.single (n + r) v :=
  Finsupp.mapDomain_single

lemma shiftFinsupp_zero_vec (r : ℤ) : shiftFinsupp r 0 = 0 :=
  Finsupp.mapDomain_zero

lemma abZ_shiftN (r : ℤ) (w : NGrp) : abZ (shiftN r w) = shiftFinsupp r (abZ w) := by
  have h1 : abN.comp (shiftN r).toMonoidHom =
      (AddMonoidHom.toMultiplicative
        (Finsupp.mapDomain.addMonoidHom (fun n : ℤ => n + r))).comp abN := by
    apply FreeGroup.ext_hom
    intro n
    simp [shiftN_of, abN, Finsupp.mapDomain_single]
  have h2 := congrFun (congrArg DFunLike.coe h1) w
  simpa [abZ, shiftFinsupp] using congrArg Multiplicative.toAdd h2

structure FoxGrp where
  vec : ℤ →₀ ℤ
  deg : ℤ

instance : Group FoxGrp where
  mul a b := ⟨a.vec + shiftFinsupp a.deg b.vec, a.deg + b.deg⟩
  one := ⟨0, 0⟩
  inv a := ⟨- shiftFinsupp (-a.deg) a.vec, -a.deg⟩
  mul_assoc a b c := by
    cases a with | mk va da =>
    cases b with | mk vb db =>
    cases c with | mk vc dc =>
    refine congrArg₂ FoxGrp.mk ?_ (add_assoc da db dc)
    change (va + shiftFinsupp da vb) + shiftFinsupp (da + db) vc =
      va + shiftFinsupp da (vb + shiftFinsupp db vc)
    rw [shiftFinsupp_add, shiftFinsupp_comp, add_assoc]
  one_mul a := by
    cases a with | mk v d =>
    refine congrArg₂ FoxGrp.mk ?_ (zero_add d)
    change 0 + shiftFinsupp 0 v = v
    rw [shiftFinsupp_zero, zero_add]
  mul_one a := by
    cases a with | mk v d =>
    refine congrArg₂ FoxGrp.mk ?_ (add_zero d)
    change v + shiftFinsupp d 0 = v
    rw [shiftFinsupp_zero_vec, add_zero]
  inv_mul_cancel a := by
    cases a with | mk v d =>
    refine congrArg₂ FoxGrp.mk ?_ (neg_add_cancel d)
    dsimp only
    exact neg_add_cancel _

def foxHom : HGrp →* FoxGrp :=
  FreeGroup.lift (fun i : Fin 2 =>
    if i = 0 then ⟨0, 1⟩ else ⟨Finsupp.single 0 1, 1⟩)

lemma foxHom_deg (h : HGrp) : (foxHom h).deg = phiZ h := by
  let proj : FoxGrp →* Multiplicative ℤ :=
    { toFun := fun x => Multiplicative.ofAdd x.deg
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hEq : proj.comp foxHom = phiH := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [proj, foxHom, phiH]
  exact congrArg Multiplicative.toAdd (congrFun (congrArg DFunLike.coe hEq) h)

def foxVec (h : HGrp) : ℤ →₀ ℤ := (foxHom h).vec

lemma foxVec_mul (h₁ h₂ : HGrp) :
    foxVec (h₁ * h₂) = foxVec h₁ + shiftFinsupp (phiZ h₁) (foxVec h₂) := by
  have h := congrArg FoxGrp.vec (foxHom.map_mul h₁ h₂)
  change foxVec (h₁ * h₂) = foxVec h₁ + shiftFinsupp (foxHom h₁).deg (foxVec h₂) at h
  rw [foxHom_deg] at h
  exact h

lemma foxHom_c_zpow (d : ℤ) : foxHom ((FreeGroup.of (0 : Fin 2)) ^ d) = ⟨0, d⟩ := by
  rw [map_zpow]
  have h0 : foxHom (FreeGroup.of (0 : Fin 2)) = ⟨0, 1⟩ := by simp [foxHom]
  rw [h0]
  have hpow : ∀ n : ℕ, (⟨0, 1⟩ : FoxGrp) ^ n = ⟨0, (n : ℤ)⟩ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, ih]
      change FoxGrp.mk (0 + shiftFinsupp (n : ℤ) 0) ((n : ℤ) + 1) = ⟨0, (n + 1 : ℕ)⟩
      simp [shiftFinsupp_zero_vec]
  cases d with
  | ofNat n => simpa using hpow n
  | negSucc n =>
    rw [zpow_negSucc, hpow (n + 1)]
    change FoxGrp.mk (- shiftFinsupp (-(n + 1 : ℤ)) 0) (-(n + 1 : ℤ)) = ⟨0, Int.negSucc n⟩
    simp [shiftFinsupp_zero_vec, Int.negSucc_eq]

lemma foxVec_vd (d : ℤ) :
    foxVec ((FreeGroup.of (0 : Fin 2)) ^ d *
      (FreeGroup.of (1 : Fin 2) * (FreeGroup.of (0 : Fin 2))⁻¹) *
      (FreeGroup.of (0 : Fin 2)) ^ (-d)) = Finsupp.single d 1 := by
  have h1 : foxHom (FreeGroup.of (1 : Fin 2)) = ⟨Finsupp.single 0 1, 1⟩ := by simp [foxHom]
  have h0 : foxHom (FreeGroup.of (0 : Fin 2)) = ⟨0, 1⟩ := by simp [foxHom]
  have h0inv : foxHom ((FreeGroup.of (0 : Fin 2))⁻¹) = ⟨0, -1⟩ := by
    rw [map_inv, h0]
    change FoxGrp.mk (- shiftFinsupp (-1) 0) (-1) = ⟨0, -1⟩
    simp [shiftFinsupp_zero_vec]
  have hvd : foxHom ((FreeGroup.of (0 : Fin 2)) ^ d *
      (FreeGroup.of (1 : Fin 2) * (FreeGroup.of (0 : Fin 2))⁻¹) *
      (FreeGroup.of (0 : Fin 2)) ^ (-d)) = ⟨Finsupp.single d 1, 0⟩ := by
    rw [map_mul, map_mul, map_mul, foxHom_c_zpow d, foxHom_c_zpow (-d), h1, h0inv]
    change FoxGrp.mk
      ((0 + shiftFinsupp d (Finsupp.single 0 1 + shiftFinsupp 1 0)) +
        shiftFinsupp (d + (1 + -1)) 0) ((d + (1 + -1)) + -d) = ⟨Finsupp.single d 1, 0⟩
    simp [shiftFinsupp_zero_vec, shiftFinsupp_single]
  exact congrArg FoxGrp.vec hvd

def pairZ (k : Type*) [Field k] (a b : ℤ →₀ ℤ) : k :=
  a.sum (fun n x => (x : k) * (b n : k))

lemma pairZ_add_left (k : Type*) [Field k] (a₁ a₂ b : ℤ →₀ ℤ) :
    pairZ k (a₁ + a₂) b = pairZ k a₁ b + pairZ k a₂ b := by
  unfold pairZ
  rw [Finsupp.sum_add_index']
  · intro n; simp
  · intro n x₁ x₂; simp [add_mul]

lemma pairZ_add_right (k : Type*) [Field k] (a b₁ b₂ : ℤ →₀ ℤ) :
    pairZ k a (b₁ + b₂) = pairZ k a b₁ + pairZ k a b₂ := by
  unfold pairZ
  simp only [Finsupp.sum, Finsupp.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

lemma pairZ_shift (k : Type*) [Field k] (r : ℤ) (a b : ℤ →₀ ℤ) :
    pairZ k (shiftFinsupp r a) (shiftFinsupp r b) = pairZ k a b := by
  unfold pairZ shiftFinsupp
  rw [Finsupp.sum_mapDomain_index]
  · refine Finsupp.sum_congr (fun n _ => ?_)
    have : (b.mapDomain (fun m => m + r)) (n + r) = b n := by
      have heq : (fun m : ℤ => m + r) = Equiv.addRight r := rfl
      rw [heq, Finsupp.mapDomain_equiv_apply]
      simp
    rw [this]
  · intro _; simp
  · intro _ _ _; simp [add_mul]

lemma pairZ_single_single (k : Type*) [Field k] (m n : ℤ) :
    pairZ k (Finsupp.single m 1) (Finsupp.single n 1) = if m = n then 1 else 0 := by
  unfold pairZ
  rw [Finsupp.sum_single_index (by simp)]
  by_cases h : m = n
  · subst h; simp
  · simp [h]

def omegaCocycle (k : Type*) [Field k] : Cochain GGrp k 2 :=
  fun g => pairZ k (abZ (g 0).left) (shiftFinsupp (phiZ (g 0).right) (foxVec (g 1).right))

lemma omegaCocycle_isCocycle (k : Type*) [Field k] :
    cochainDiff (1 : Representation k GGrp k) 2 (omegaCocycle k) = 0 := by
  ext g
  rw [cochainDiff_apply, Fin.sum_univ_two]
  simp only [MonoidHom.one_apply, Module.End.one_apply, Fin.val_zero, Fin.val_one,
    Nat.zero_add, pow_one, neg_one_smul, show (1 : ℕ) + 1 = 2 by rfl,
    show (2 : ℕ) + 1 = 3 by rfl, show (-1 : k) ^ 2 = 1 by norm_num,
    show (-1 : k) ^ 3 = -1 by norm_num, one_smul, Pi.zero_apply]
  let g0 := g 0; let g1 := g 1; let g2 := g 2
  have h1 : omegaCocycle k (fun j => g j.succ) =
      pairZ k (abZ g1.left) (shiftFinsupp (phiZ g1.right) (foxVec g2.right)) := rfl
  have h2 : omegaCocycle k (faceMul (0 : Fin 2) g) =
      pairZ k (abZ g0.left) (shiftFinsupp (phiZ g0.right + phiZ g1.right) (foxVec g2.right)) +
      pairZ k (abZ g1.left) (shiftFinsupp (phiZ g1.right) (foxVec g2.right)) := by
    have hf0 : faceMul (0 : Fin 2) g 0 = g0 * g1 := by simp [faceMul, g0, g1]
    have hf1 : faceMul (0 : Fin 2) g 1 = g2 := by simp [faceMul, g2]
    simp only [omegaCocycle, hf0, hf1, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      abZ_mul, alphaAct, MonoidHom.coe_mk, OneHom.coe_mk, abZ_shiftN, phiZ_mul, pairZ_add_left]
    congr 1
    rw [← shiftFinsupp_comp, pairZ_shift]
  have h3 : omegaCocycle k (faceMul (1 : Fin 2) g) =
      pairZ k (abZ g0.left) (shiftFinsupp (phiZ g0.right) (foxVec g1.right)) +
      pairZ k (abZ g0.left) (shiftFinsupp (phiZ g0.right + phiZ g1.right) (foxVec g2.right)) := by
    have hf0 : faceMul (1 : Fin 2) g 0 = g0 := by simp [faceMul, g0]
    have hf1 : faceMul (1 : Fin 2) g 1 = g1 * g2 := by simp [faceMul, g1, g2]
    simp only [omegaCocycle, hf0, hf1, SemidirectProduct.mul_right, foxVec_mul,
      shiftFinsupp_add, shiftFinsupp_comp, pairZ_add_right]
  have h4 : omegaCocycle k (fun j => g j.castSucc) =
      pairZ k (abZ g0.left) (shiftFinsupp (phiZ g0.right) (foxVec g1.right)) := rfl
  rw [h1, h2, h3, h4]
  ring

def tElem : GGrp := SemidirectProduct.inr (FreeGroup.of 0)
def u0Elem : GGrp := SemidirectProduct.inl (FreeGroup.of 0)
def v0Elem : GGrp := SemidirectProduct.inr (FreeGroup.of 1 * (FreeGroup.of 0)⁻¹)
def vElem (d : ℤ) : GGrp := tElem ^ d * v0Elem * tElem ^ (-d)

lemma tElem_zpow (d : ℤ) : tElem ^ d = SemidirectProduct.inr ((FreeGroup.of 0) ^ d) :=
  (SemidirectProduct.inr.map_zpow (FreeGroup.of 0) d).symm

lemma phiZ_c_zpow (d : ℤ) : phiZ ((FreeGroup.of (0 : Fin 2)) ^ d) = d := by
  simp [phiZ, phiH, map_zpow]

lemma inl_left_eq (w : NGrp) : (SemidirectProduct.inl w : GGrp).left = w := rfl
lemma inl_right_eq (w : NGrp) : (SemidirectProduct.inl w : GGrp).right = 1 := rfl
lemma inr_left_eq (h : HGrp) : (SemidirectProduct.inr h : GGrp).left = 1 := rfl
lemma inr_right_eq (h : HGrp) : (SemidirectProduct.inr h : GGrp).right = h := rfl

lemma t_conj_u0 (d : ℤ) :
    tElem ^ d * u0Elem * tElem ^ (-d) = SemidirectProduct.inl (FreeGroup.of d) := by
  rw [tElem_zpow d, tElem_zpow (-d), u0Elem]
  apply SemidirectProduct.ext
  · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      inr_left_eq, inr_left_eq, inr_right_eq, inl_left_eq, inl_right_eq, one_mul, mul_one,
      map_one, mul_one]
    change shiftN (phiZ ((FreeGroup.of (0 : Fin 2)) ^ d)) (FreeGroup.of 0) = FreeGroup.of d
    rw [phiZ_c_zpow, shiftN_of, zero_add]
  · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, inr_right_eq, inr_right_eq,
      inl_right_eq, inl_right_eq, mul_one, ← zpow_add, add_neg_cancel, zpow_zero]

lemma vElem_right (d : ℤ) :
    (vElem d).right = (FreeGroup.of (0 : Fin 2)) ^ d *
      (FreeGroup.of (1 : Fin 2) * (FreeGroup.of (0 : Fin 2))⁻¹) *
      (FreeGroup.of (0 : Fin 2)) ^ (-d) := by
  rw [vElem, tElem_zpow d, tElem_zpow (-d), v0Elem]
  simp only [SemidirectProduct.mul_right, inr_right_eq]

lemma vElem_left (d : ℤ) : (vElem d).left = 1 := by
  rw [vElem, tElem_zpow d, tElem_zpow (-d), v0Elem]
  simp only [SemidirectProduct.mul_left, inr_left_eq, map_one, mul_one]

lemma phiZ_vElem_right (d : ℤ) : phiZ (vElem d).right = 0 := by
  rw [vElem_right, phiZ_mul, phiZ_mul, phiZ_mul, phiZ_c_zpow, phiZ_c_zpow, phiZ_inv,
    phiZ_of, phiZ_of]
  omega

lemma u0_comm_vElem (d : ℤ) : u0Elem * vElem d = vElem d * u0Elem := by
  apply SemidirectProduct.ext
  · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, u0Elem,
      inl_left_eq, inl_right_eq, vElem_left]
    simp only [alphaAct, MonoidHom.coe_mk, OneHom.coe_mk, phiZ_vElem_right, map_one,
      one_mul, mul_one, shiftN_of, add_zero]
  · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, u0Elem, inl_right_eq,
      one_mul, mul_one]

lemma omega_comm_val (k : Type*) [Field k] (d : ℤ) :
    omegaCocycle k ![u0Elem, vElem d] - omegaCocycle k ![vElem d, u0Elem] =
      if d = 0 then (1 : k) else 0 := by
  have h1 : omegaCocycle k ![u0Elem, vElem d] = if d = 0 then (1 : k) else 0 := by
    have hul : u0Elem.left = FreeGroup.of 0 := rfl
    have hur : u0Elem.right = 1 := rfl
    simp only [omegaCocycle, Matrix.cons_val_zero, Matrix.cons_val_one,
      hul, hur, phiZ_one, shiftFinsupp_zero, abZ_of, vElem_right, foxVec_vd, pairZ_single_single]
    by_cases hd : d = 0
    · subst hd; simp
    · simp [hd, Ne.symm hd]
  have h2 : omegaCocycle k ![vElem d, u0Elem] = 0 := by
    simp [omegaCocycle, vElem_left, abZ, pairZ]
  rw [h1, h2, sub_zero]

lemma not_isProAlgLeftExact_GGrp (k : Type) [Field k] :
    ¬ IsProAlgLeftExact k (SemidirectProduct.inl : NGrp →* GGrp) := by
  intro hsurj
  let f : NGrp → k := fun w => ((abZ w) 0 : k)
  have hf_add : ∀ w₁ w₂ : NGrp, f (w₁ * w₂) = f w₁ + f w₂ := by
    intro w₁ w₂; simp [f, abZ_mul]
  have hf_rep : IsRepFun k f := by
    have hfin : Set.Finite ({f, fun _ : NGrp => (1 : k)} : Set (NGrp → k)) :=
      (Set.finite_singleton _).insert _
    have : FiniteDimensional k
        (Submodule.span k ({f, fun _ : NGrp => (1 : k)} : Set (NGrp → k))) :=
      FiniteDimensional.span_of_finite k hfin
    refine isRepFun_of_le (Submodule.span k ({f, fun _ : NGrp => (1 : k)} : Set (NGrp → k))) ?_
    intro a
    have hEq : rightTranslate a f = f + f a • (fun _ => (1 : k)) := by
      ext w; simp [rightTranslate, hf_add]
    rw [hEq]
    exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨g, hg_rep, hg_eq⟩ := hsurj f hf_rep
  obtain ⟨U, hU, hUmem⟩ := isRepFun_conj_shift_finiteDimensional hg_rep tElem u0Elem
  have : FiniteDimensional k U := hU
  apply not_finiteDimensional_delta_shifts U
  intro s
  have hEq : (fun d : ℤ => if d + s = 0 then (1 : k) else 0) =
      (fun d : ℤ => g (tElem ^ (d + s) * u0Elem * tElem ^ (-(d + s)))) := by
    ext d
    rw [t_conj_u0 (d + s), hg_eq]
    simp only [f, abZ_of]
    by_cases h : d + s = 0
    · rw [h]; simp
    · simp [h]
  rw [hEq]
  exact hUmem s

lemma not_isAlgebraicallyGood_GGrp (k : Type) [Field k] :
    ¬ IsAlgebraicallyGood k GGrp := by
  intro hgood
  have hsurj := (hgood k (1 : Representation k GGrp k) 1).2
  let ω_coc : GroupCocycle (1 : Representation k GGrp k) 2 :=
    ⟨omegaCocycle k, omegaCocycle_isCocycle k⟩
  obtain ⟨x, hx⟩ := hsurj (Submodule.Quotient.mk ω_coc)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hdiff : Submodule.Quotient.mk (⟨x.1, x.2.2⟩ - ω_coc) =
      (0 : GroupCohomology (1 : Representation k GGrp k) 1) := by
    rw [Submodule.Quotient.mk_sub, sub_eq_zero]; exact hx
  rw [Submodule.Quotient.mk_eq_zero] at hdiff
  obtain ⟨F, hF⟩ := hdiff
  have hcomm : ∀ d : ℤ,
      x.1 ![u0Elem, vElem d] - x.1 ![vElem d, u0Elem] = if d = 0 then (1 : k) else 0 := by
    intro d
    have hF1 := congrFun hF ![u0Elem, vElem d]
    have hF2 := congrFun hF ![vElem d, u0Elem]
    have hd_comm : cochainDiff (1 : Representation k GGrp k) 1 F ![u0Elem, vElem d] -
        cochainDiff (1 : Representation k GGrp k) 1 F ![vElem d, u0Elem] = 0 := by
      have heval : ∀ a b : GGrp,
          cochainDiff (1 : Representation k GGrp k) 1 F ![a, b] =
            F ![b] - F ![a * b] + F ![a] := by
        intro a b
        rw [cochainDiff_apply, Fin.sum_univ_one]
        have hs0 : (fun j : Fin 1 => (![a, b] : Fin 2 → GGrp) j.succ) = ![b] := by
          funext j; fin_cases j; rfl
        have hs1 : faceMul (0 : Fin 1) ![a, b] = ![a * b] := by
          funext j; fin_cases j; simp [faceMul]
        have hs2 : (fun j : Fin 1 => (![a, b] : Fin 2 → GGrp) j.castSucc) = ![a] := by
          funext j; fin_cases j; rfl
        rw [hs0, hs1, hs2]
        simp only [MonoidHom.one_apply, Module.End.one_apply, Fin.val_zero, Nat.zero_add,
          pow_one, neg_one_smul, show (1 : ℕ) + 1 = 2 by rfl,
          show (-1 : k) ^ 2 = 1 by norm_num, one_smul]
        ring
      rw [heval, heval, u0_comm_vElem d]
      ring
    have hF1' : cochainDiff (1 : Representation k GGrp k) 1 F ![u0Elem, vElem d] =
        x.1 ![u0Elem, vElem d] - omegaCocycle k ![u0Elem, vElem d] := hF1
    have hF2' : cochainDiff (1 : Representation k GGrp k) 1 F ![vElem d, u0Elem] =
        x.1 ![vElem d, u0Elem] - omegaCocycle k ![vElem d, u0Elem] := hF2
    have hsub : (x.1 ![u0Elem, vElem d] - omegaCocycle k ![u0Elem, vElem d]) -
        (x.1 ![vElem d, u0Elem] - omegaCocycle k ![vElem d, u0Elem]) = 0 := by
      rw [← hF1', ← hF2']
      exact hd_comm
    rw [← omega_comm_val k d]
    linear_combination hsub
  have halg_shifts : ∀ c : Cochain GGrp k 2, c ∈ AlgCochain k GGrp k 2 →
      ∃ U : Submodule k (ℤ → k), FiniteDimensional k U ∧
        ∀ s : ℤ, (fun d : ℤ => c ![u0Elem, vElem (d + s)] - c ![vElem (d + s), u0Elem]) ∈ U := by
    intro c hc
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
    · rintro _ ⟨f, val, hf, rfl⟩
      obtain ⟨U₀, hU₀, hm₀⟩ := isRepFun_conj_shift_finiteDimensional (hf 0) tElem v0Elem
      obtain ⟨U₁, hU₁, hm₁⟩ := isRepFun_conj_shift_finiteDimensional (hf 1) tElem v0Elem
      have := hU₀; have := hU₁
      refine ⟨U₀ ⊔ U₁, inferInstance, fun s => ?_⟩
      have hEq : (fun d : ℤ =>
            (∏ i : Fin 2, f i (![u0Elem, vElem (d + s)] i)) • val -
            (∏ i : Fin 2, f i (![vElem (d + s), u0Elem] i)) • val) =
          (f 0 u0Elem * val) •
            (fun d : ℤ => f 1 (tElem ^ (d + s) * v0Elem * tElem ^ (-(d + s)))) -
          (f 1 u0Elem * val) •
            (fun d : ℤ => f 0 (tElem ^ (d + s) * v0Elem * tElem ^ (-(d + s)))) := by
        ext d
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          vElem, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hEq]
      exact Submodule.sub_mem _
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (hm₁ s)))
        (Submodule.mem_sup_left (Submodule.smul_mem _ _ (hm₀ s)))
    · refine ⟨⊥, inferInstance, fun _ => ?_⟩
      have h0' : (fun _ : ℤ => (0 : k) - 0) = 0 := by ext _; simp
      exact h0'.symm ▸ Submodule.zero_mem _
    · rintro c₁ c₂ _ _ ⟨U₁, hU₁, hm₁⟩ ⟨U₂, hU₂, hm₂⟩
      have := hU₁; have := hU₂
      refine ⟨U₁ ⊔ U₂, inferInstance, fun s => ?_⟩
      have hEq : (fun d : ℤ => (c₁ + c₂) ![u0Elem, vElem (d + s)] -
            (c₁ + c₂) ![vElem (d + s), u0Elem]) =
          (fun d : ℤ => c₁ ![u0Elem, vElem (d + s)] - c₁ ![vElem (d + s), u0Elem]) +
          (fun d : ℤ => c₂ ![u0Elem, vElem (d + s)] - c₂ ![vElem (d + s), u0Elem]) := by
        ext d; simp; ring
      rw [hEq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (hm₁ s)) (Submodule.mem_sup_right (hm₂ s))
    · rintro a c₁ _ ⟨U₁, hU₁, hm₁⟩
      have := hU₁
      refine ⟨U₁, inferInstance, fun s => ?_⟩
      have hEq : (fun d : ℤ => (a • c₁) ![u0Elem, vElem (d + s)] -
            (a • c₁) ![vElem (d + s), u0Elem]) =
          a • (fun d : ℤ => c₁ ![u0Elem, vElem (d + s)] - c₁ ![vElem (d + s), u0Elem]) := by
        ext d; simp [smul_eq_mul]; ring
      rw [hEq]
      exact Submodule.smul_mem _ _ (hm₁ s)
  obtain ⟨U, hU, hUmem⟩ := halg_shifts x.1 x.2.1
  have : FiniteDimensional k U := hU
  apply not_finiteDimensional_delta_shifts U
  intro s
  have hEq : (fun d : ℤ => if d + s = 0 then (1 : k) else 0) =
      (fun d : ℤ => x.1 ![u0Elem, vElem (d + s)] - x.1 ![vElem (d + s), u0Elem]) := by
    ext d; exact (hcomm (d + s)).symm
  rw [hEq]
  exact hUmem s

theorem solved_main :
    ∀ (k : Type) [Field k] [CharZero k],
      (∃ (N G H : Type) (_ : Group N) (_ : Group G) (_ : Group H)
         (ι : N →* G) (π : G →* H),
         IsShortExact ι π ∧
         IsAlgebraicallyGood k N ∧
         IsAlgebraicallyGood k H ∧
         ¬ IsAlgebraicallyGood k G) ∧
      (∃ (N G H : Type) (_ : Group N) (_ : Group G) (_ : Group H)
         (ι : N →* G) (π : G →* H),
         IsShortExact ι π ∧ ¬ IsProAlgLeftExact k ι) := by
  intro k _ _
  refine ⟨⟨NGrp, GGrp, HGrp, inferInstance, inferInstance, inferInstance,
      SemidirectProduct.inl, SemidirectProduct.rightHom,
      shortExact_GGrp, freeGroup_isAlgebraicallyGood k ℤ,
      freeGroup_isAlgebraicallyGood k (Fin 2), not_isAlgebraicallyGood_GGrp k⟩,
    ⟨NGrp, GGrp, HGrp, inferInstance, inferInstance, inferInstance,
      SemidirectProduct.inl, SemidirectProduct.rightHom,
      shortExact_GGrp, not_isProAlgLeftExact_GGrp k⟩⟩

end

end OMA.P_mo_342331

theorem OMA.solution : type_of% @OMA.S_mo_342331.main :=
  OMA.P_mo_342331.solved_main
