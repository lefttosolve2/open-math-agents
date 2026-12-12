import OMAStatements.S_mo_61568
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_61568 Function
namespace Proof_S_mo_61568
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] {k : ℕ}
  {ρ : Representation ℂ G V} {φ : Form V k}

private lemma colZero {row col : Fin k → ℕ} (hy : YoungType row col φ)
    (v : Fin k → V) {i j : Fin k} (hne : i ≠ j)
    (hc : col i = col j) (hv : v i = v j) : φ v = 0 := by
  obtain ⟨ψ,hψ⟩ := hy
  let s := Equiv.swap i j
  have cs (a : Fin k) : col (s a) = col a := by
    by_cases h : a = i
    · simp [h, s, hc]
    by_cases h' : a = j
    · simp [h', s, hc]
    exact congrArg col (Equiv.swap_apply_of_ne_of_ne h h')
  have vs (a : Fin k) : v (s a) = v a := by
    by_cases h : a = i
    · simp [h, s, hv]
    by_cases h' : a = j
    · simp [h', s, hv]
    exact congrArg v (Equiv.swap_apply_of_ne_of_ne h h')
  let F := fun σ : Equiv.Perm (Fin k) =>
    if ∀ i, col (σ i) = col i then
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * ∑ τ : Equiv.Perm (Fin k),
        if ∀ i, row (τ i) = row i then ψ (fun i => v (σ (τ i))) else 0
    else 0
  have hs : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap hne
  have hn (σ : Equiv.Perm (Fin k)) : F (s * σ) = -F σ := by
    simp only [F, Equiv.Perm.mul_apply, map_mul, hs, cs, vs]
    split <;> simp
  have he := Equiv.sum_comp (Equiv.mulLeft s) F
  change (∑ σ, F (s * σ)) = ∑ σ, F σ at he
  simp_rw [hn, Finset.sum_neg_distrib] at he
  rw [hψ v]
  change (∑ σ, F σ) = 0
  linear_combination -he / 2

-- The radical in each individual slot is an invariant subspace.
private lemma fullSlot (hr : ρ.IsIrreducible) (hφ : φ ≠ 0) (hi : Invariant ρ φ)
    (t : Fin k) (x : V) (hx : x ≠ 0) :
    ∃ v : Fin k → V, v t = x ∧ φ v ≠ 0 := by
  let R : Submodule ℂ V :=
    { carrier := {y | ∀ v : Fin k → V, φ (update v t y) = 0}
      zero_mem' := fun v => φ.map_update_zero v t
      add_mem' := fun {y z} hy hz v => by rw [φ.map_update_add, hy v, hz v, add_zero]
      smul_mem' := fun c y hy v => by rw [φ.map_update_smul, hy v, smul_zero] }
  have hs (g : G) {y : V} (hy : y ∈ R) : ρ g y ∈ R := by
    intro v
    let u : Fin k → V := fun i => ρ g⁻¹ (v i)
    have he : update v t (ρ g y) = fun i => ρ g (update u t y i) := by
      funext i
      by_cases h : i = t
      · simp [h]
      · simp [h,u]
    rw [he, hi, hy u]
  let S : Subrepresentation ρ := ⟨R,hs⟩
  have hb : S = ⊥ := by
    rcases hr.eq_bot_or_eq_top S with h | h
    · exact h
    · exfalso
      apply hφ
      ext v
      have hv : v t ∈ S.toSubmodule := h.symm ▸ (show v t ∈ (⊤ : Subrepresentation ρ).toSubmodule
        from Submodule.mem_top)
      change ∀ u, φ (update u t (v t)) = 0 at hv
      simpa using hv v
  by_contra! hn
  have hm : x ∈ S.toSubmodule := fun v => hn _ (update_self t x v)
  rw [hb] at hm
  exact hx hm

-- Replace one free slot by a basis vector without losing nonvanishing.
private lemma replaceSlot {J : Type} (b : Module.Basis J ℂ V) (t : Fin k)
    (x : Fin k → V) (hx : φ x ≠ 0) : ∃ j, φ (update x t (b j)) ≠ 0 := by
  by_contra! hn
  apply hx
  have he := b.linearCombination_repr (x t)
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at he
  calc
    φ x = φ (update x t (x t)) := by simp
    _ = 0 := by
      rw [← he, φ.map_update_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [φ.map_update_smul, hn, smul_zero]

private lemma prescribe {J : Type} (b : Module.Basis J ℂ V) (t : Fin k) (j : J)
    (hr : ρ.IsIrreducible) (hφ : φ ≠ 0) (hi : Invariant ρ φ) :
    ∃ a : Fin k → J, a t = j ∧ φ (fun i => b (a i)) ≠ 0 := by
  obtain ⟨v,hvt,hv⟩ := fullSlot hr hφ hi t (b j) (b.ne_zero j)
  have h (s : Finset (Fin k)) : t ∉ s →
      ∃ x : Fin k → V, x t = b j ∧ φ x ≠ 0 ∧ ∀ i ∈ s, x i ∈ Set.range b := by
    induction s using Finset.induction with
    | empty => exact fun _ => ⟨v,hvt,hv,by simp⟩
    | @insert i s _ ih =>
      intro ht
      rw [Finset.mem_insert, not_or] at ht
      obtain ⟨x,hxt,hx,hb⟩ := ih ht.2
      obtain ⟨l,hl⟩ := replaceSlot b i x hx
      refine ⟨update x i (b l), by rw [update_of_ne ht.1,hxt], hl, ?_⟩
      intro m hm
      by_cases hmi : m = i
      · exact ⟨l, by simp [hmi]⟩
      · rw [update_of_ne hmi]
        exact hb m ((Finset.mem_insert.mp hm).resolve_left hmi)
  obtain ⟨x,hxt,hx,hb⟩ := h (Finset.univ.erase t) (by simp)
  have all (i : Fin k) : ∃ l : J, b l = x i := by
    by_cases hit : i = t
    · exact ⟨j, by rw [hit,hxt]⟩
    · exact hb i (by simp [hit])
  choose a ha using all
  exact ⟨a, b.injective ((ha t).trans hxt), by rwa [show (fun i => b (a i)) = x from funext ha]⟩

private lemma spectral (hr : ρ.IsIrreducible) : Spectral ρ := by
  intro k row col φ hφ hi hy g J b z he t j
  obtain ⟨a,hj,ha⟩ := prescribe b t j hr hφ hi
  refine ⟨a,hj,ha,?_,?_⟩
  · intro i l hc hil
    by_contra hne
    exact ha (colZero hy _ hne hc (congrArg b hil))
  · have h := hi g (fun i => b (a i))
    simp_rw [he] at h
    rw [φ.map_smul_univ, smul_eq_mul] at h
    exact mul_right_cancel₀ ha (h.trans (one_mul _).symm)

-- Restricting to the factor G recovers ρ. Thus every invariant
-- subspace of the new representation is already invariant for ρ.
private lemma irreducible {H : Type} [Group H] (hr : ρ.IsIrreducible)
    {τ : Representation ℂ (G × H) V} (h : ∀ g v, τ (g,1) v = ρ g v) : τ.IsIrreducible := by
  let R : Subrepresentation τ → Subrepresentation ρ := fun S =>
    ⟨S.toSubmodule, fun g {v} hv => by rw [← h]; exact S.apply_mem_toSubmodule _ hv⟩
  have f : Injective R := fun _ _ he =>
    Subrepresentation.toSubmodule_injective (congrArg (fun S : Subrepresentation ρ => S.toSubmodule) he)
  have hbot : R ⊥ = ⊥ := Subrepresentation.toSubmodule_injective rfl
  have htop : R ⊤ = ⊤ := Subrepresentation.toSubmodule_injective rfl
  have hb : (⊥ : Subrepresentation ρ) ≠ ⊤ := bot_ne_top
  have hne : (⊥ : Subrepresentation τ) ≠ ⊤ :=
    fun he => hb (hbot.symm.trans ((congrArg R he).trans htop))
  exact { exists_pair_ne := ⟨⊥,⊤,hne⟩
          eq_bot_or_eq_top := fun S => (hr.eq_bot_or_eq_top (R S)).imp
            (fun he => f (he.trans hbot.symm)) (fun he => f (he.trans htop.symm)) }

private lemma degree (n d : ℕ) (h : ∀ u : rootsOfUnity d ℂ, u.val.val ^ n = 1) :
    d ∣ n := by
  by_cases hn : n = 0
  · rw [hn]; exact dvd_zero _
  by_cases hd : d = 0
  · have hp := Complex.isPrimitiveRoot_exp (n+1) (Nat.succ_ne_zero _)
    let u := rootsOfUnity.mkOfPowEq _ hp.pow_eq_one
    have he : n+1 ∣ n :=
      hp.dvd_of_pow_eq_one _ (h ⟨u.val, by simp [hd]⟩)
    exact False.elim ((Nat.lt_succ_self n).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) he))
  · let _ : NeZero d := ⟨hd⟩
    have hp := Complex.isPrimitiveRoot_exp d hd
    exact hp.dvd_of_pow_eq_one _ (h (rootsOfUnity.mkOfPowEq _ hp.pow_eq_one))

private lemma invCriterion {d : ℕ} {τ : Representation ℂ (G × rootsOfUnity d ℂ) V}
    (h : ∀ g u v, τ (g,u) v = u.val.val • ρ g v) :
    Invariant τ φ ↔ φ = 0 ∨ d ∣ k ∧ Invariant ρ φ := by
  constructor
  · intro hi
    by_cases hz : φ = 0
    · exact Or.inl hz
    right
    constructor
    · have hex : ∃ v, φ v ≠ 0 := by
        by_contra! hf
        exact hz (MultilinearMap.ext hf)
      obtain ⟨v,hv⟩ := hex
      apply degree
      intro u
      have he := hi (1,u) v
      simp only [h, map_one, Module.End.one_apply] at he
      rw [φ.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at he
      exact mul_right_cancel₀ hv (he.trans (one_mul _).symm)
    · intro g v
      simpa [h] using hi (g,1) v
  · rintro (rfl | ⟨hd, hi⟩)
    · exact fun _ _ => rfl
    · rintro ⟨g,u⟩ v
      have he : u.val.val ^ k = 1 :=
        (mem_rootsOfUnity' k u.val).mp (rootsOfUnity_le_of_dvd hd u.property)
      simp_rw [h]
      rw [φ.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        he, one_smul, hi g v]

private lemma scalars (hr : ρ.IsIrreducible) : ScalarExtensions ρ := by
  intro d
  let τ : Representation ℂ (G × rootsOfUnity d ℂ) V :=
    { toFun := fun p => p.2.val.val • ρ p.1
      map_one' := by simp
      map_mul' := by
        rintro ⟨g,u⟩ ⟨h,v⟩
        ext w
        simp [Module.End.mul_apply, mul_smul]
        exact smul_comm _ _ _ }
  have h (g : G) (u : rootsOfUnity d ℂ) (v : V) :
      τ (g,u) v = u.val.val • ρ g v := rfl
  refine ⟨τ, irreducible hr (fun g v => by simp [h]), h, fun _ _ => invCriterion h, ?_, ?_, ?_⟩
  · intro φ
    rw [invCriterion h]
    constructor
    · rintro (rfl | ⟨_,hi⟩)
      · exact fun _ _ => rfl
      · exact hi
    · exact fun hi => Or.inr ⟨dvd_refl _,hi⟩
  · intro hd φ hi
    exact ((invCriterion h).mp hi).resolve_right
      (fun ha => hd.not_ge (Nat.le_of_dvd (by decide) ha.1))
  · intro hd n hn φ hi
    exact ((invCriterion h).mp hi).resolve_right
      (fun ha => hn.ne' (zero_dvd_iff.mp (hd ▸ ha.1)))

end Proof_S_mo_61568
open Proof_S_mo_61568

theorem OMA.solution : type_of% @OMA.S_mo_61568.main := by
  intro G V _ _ _ ρ hr
  exact ⟨fun _ _ hφ hi => fullSlot hr hφ hi, spectral hr, scalars hr⟩
