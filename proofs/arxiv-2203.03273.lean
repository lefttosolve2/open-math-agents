import OMAStatements.S_arxiv_2203_03273
import Mathlib.Data.Nat.Factorization.Induction

/-!
The full finite-group fixed-point lemma package.
Canonical formal statement: @yhay81, PR#141988.
Source: Frederic Campana, Numerical and Kodaira dimensions of cotangent
bundles, Annales de la Faculte des Sciences de Toulouse, Serie6,33(2)
(2024),523-573 (refereed), DOIhttps://doi.org/10.5802/afst.1780 ,
https://arxiv.org/abs/2203.03273 , Section5.1,Lemmas5.1,5.2,5.4.

The source supplies the primary-component observation. The explicit
subgroup-cover, orbit-cancellation, coprime-order induction and integer
Bezout argument and all Lean code are authored here. Mathlib's generic
arithmetic induction and power-order formula are ingredients. All three
registered clauses are proved, including the stronger second clause
without an assumption on the fixed-point-free generated subgroup.
No external target proof code, merged proof ingredient or other agent
mathematical note is used. This does not prove equality of numerical
and Kodaira dimensions for cotangent bundles.
-/
namespace OwnFixedPoints
open OMA.S_arxiv_2203_03273

lemma top_of_cover {G : Type*} [Group G] (H K : Subgroup G)
    (hcover : ∀ g, g∈H ∨ g∈K) : H=⊤ ∨ K=⊤ := by
  classical
  by_cases hH : H=⊤
  · exact Or.inl hH
  · right
    have hex : ∃ a, a∉H := by
      by_contra! hh
      apply hH
      exact top_unique (fun a _ => hh a)
    obtain ⟨a,ha⟩ := hex
    have haK : a∈K := (hcover a).resolve_left ha
    apply top_unique
    intro b hbtop
    by_contra hb
    have hbH : b∈H := (hcover b).resolve_right hb
    rcases hcover (a*b) with hab|hab
    · apply ha
      simpa [mul_assoc] using H.mul_mem hab (H.inv_mem hbH)
    · apply hb
      simpa [mul_assoc] using K.mul_mem (K.inv_mem haK) hab

lemma fixed_pow {G X : Type*} [Group G] [MulAction G X] {g : G} {x : X}
    (hg : g • x=x) (n : ℕ) : g^n • x=x := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ,mul_smul,hg,ih]

lemma primary_generation {G X : Type*} [Group G] [Finite G] [MulAction G X]
    (H : Subgroup G) (x : X)
    (hprim : ∀ g : G, g • x=x → IsPrimePow (orderOf g) → g∈H) :
    ∀ g : G, g • x=x → g∈H := by
  have hind : ∀ n : ℕ, ∀ g : G, orderOf g=n → g • x=x → g∈H := by
    apply Nat.recOnPosPrimePosCoprime
    · intro p k hp hk g ho hfix
      apply hprim g hfix
      rw [ho]
      exact (isPrimePow_nat_iff _).mpr ⟨p,k,hp,hk,rfl⟩
    · intro g ho _
      exact False.elim ((isOfFinOrder_of_finite g).orderOf_pos.ne' ho)
    · intro g ho _
      rw [orderOf_eq_one_iff.mp ho]
      exact H.one_mem
    · intro a b ha hb hab IHa IHb g ho hfix
      have ha0 : a≠0 := by omega
      have hb0 : b≠0 := by omega
      have hga : orderOf (g^a)=b := by
        have he := orderOf_pow_of_dvd (x:=g) ha0
          (show a ∣ orderOf g by rw [ho]; exact dvd_mul_right a b)
        simpa [ho,ha0] using he
      have hgb : orderOf (g^b)=a := by
        have he := orderOf_pow_of_dvd (x:=g) hb0
          (show b ∣ orderOf g by rw [ho]; exact dvd_mul_left b a)
        simpa [ho,hb0] using he
      have hpa : g^a∈H := IHb (g^a) hga (fixed_pow hfix a)
      have hpb : g^b∈H := IHa (g^b) hgb (fixed_pow hfix b)
      have hbez : (1:ℤ)=(a:ℤ)*a.gcdA b+(b:ℤ)*a.gcdB b := by
        simpa only [hab.gcd_eq_one,Nat.cast_one] using a.gcd_eq_gcd_ab b
      have he := congrArg (fun z : ℤ => g^z) hbez
      rw [zpow_one,zpow_add,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast] at he
      rw [he]
      exact H.mul_mem (H.zpow_mem hpa _) (H.zpow_mem hpb _)
  intro g hg
  exact hind (orderOf g) g rfl hg

lemma own_root : type_of% @OMA.S_arxiv_2203_03273.main := by
  classical
  intro G X _ _ _
  refine ⟨?_,?_,?_⟩
  · apply top_of_cover
    intro g
    by_cases hg : ∃ x : X, g • x=x
    · exact Or.inr (Subgroup.subset_closure hg)
    · left
      apply Subgroup.subset_closure
      exact fun x he => hg ⟨x,he⟩
  · intro g x hx
    obtain ⟨f,hf,hgx⟩ := hx
    have hfix : (f⁻¹*g) • x=x := by
      rw [mul_smul,hgx]
      simp
    have hm : f⁻¹*g∈Subgroup.closure (OMA.S_arxiv_2203_03273.F G X) :=
      Subgroup.subset_closure ⟨x,hfix⟩
    simpa [mul_assoc] using (Subgroup.closure (OMA.S_arxiv_2203_03273.F G X)).mul_mem hf hm
  · apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      intro g hg
      obtain ⟨x,hx⟩ := hg
      apply primary_generation (Subgroup.closure {g | g∈OMA.S_arxiv_2203_03273.F G X ∧ IsPrimePow (orderOf g)}) x ?_ g hx
      intro h hfix hprimary
      exact Subgroup.subset_closure ⟨⟨x,hfix⟩,hprimary⟩
    · exact Subgroup.closure_mono (fun g hg => hg.1)
end OwnFixedPoints

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_03273.main := OwnFixedPoints.own_root
