import OMAStatements.S_arxiv_2409_00645
import Mathlib

namespace D8Cayley
open OMA.S_arxiv_2409_00645

lemma R_mul {G : Type*} [Group G] (m : ℕ) (g h : G) :
    R m (g*h)=R m h*R m g := by
  apply Equiv.ext
  rintro ⟨i,x⟩
  simp [R,Equiv.Perm.mul_apply,mul_assoc]

lemma R_injective {G : Type*} [Group G] {m : ℕ} (i : Fin m) :
    Function.Injective (R (G := G) m) := by
  intro g h he
  have hx := congrArg (fun p : Equiv.Perm (Fin m × G) => (p (i,1)).2) he
  simpa [R] using hx

lemma normalizer_form {G : Type*} [Group G] [Fintype G] {m : ℕ}
    (i₀ : Fin m) (n : Equiv.Perm (Fin m × G)) (hn : Normalizes m n) :
    ∃ α : G ≃* G, ∃ σ : Equiv.Perm (Fin m), ∃ h : Fin m → G,
      ∀ i x, n (i,x)=(σ i,h i*α x) := by
  classical
  have hex (g : G) : ∃ b : G, n*R m g*n⁻¹=R m b := by
    obtain ⟨b,hb⟩ := (hn (R m g)).mp ⟨g,rfl⟩
    exact ⟨b,hb.symm⟩
  choose β hβ using hex
  have hmul (g h : G) : β (g*h)=β g*β h := by
    apply R_injective i₀
    calc
      R m (β (g*h)) = n*R m (g*h)*n⁻¹ := (hβ (g*h)).symm
      _ = n*(R m h*R m g)*n⁻¹ := by rw [R_mul]
      _ = (n*R m h*n⁻¹)*(n*R m g*n⁻¹) := by group
      _ = R m (β h)*R m (β g) := by rw [hβ,hβ]
      _ = R m (β g*β h) := (R_mul m _ _).symm
  have hinj : Function.Injective β := by
    intro g h he
    have hc : n*R m g*n⁻¹=n*R m h*n⁻¹ :=
      (hβ g).trans ((congrArg (R m) he).trans (hβ h).symm)
    exact R_injective i₀ (mul_left_cancel (mul_right_cancel hc))
  let α : G ≃* G := MulEquiv.mk'
    (Equiv.ofBijective β ⟨hinj,Finite.surjective_of_injective hinj⟩) hmul
  have hc (g : G) : n*R m g*n⁻¹=R m (α g) := hβ g
  have hact (i : Fin m) (x g : G) :
      n (i,x*g)=((n (i,x)).1,(n (i,x)).2*α g) := by
    have he := congrArg (fun p : Equiv.Perm (Fin m × G) => p (n (i,x))) (hc g)
    simpa [R,Equiv.Perm.mul_apply,Prod.map_def] using he
  let rawσ : Fin m → Fin m := fun i => (n (i,1)).1
  let h : Fin m → G := fun i => (n (i,1)).2
  have hf (i : Fin m) (x : G) : n (i,x)=(rawσ i,h i*α x) := by
    simpa [rawσ,h] using hact i 1 x
  have hσ : Function.Injective rawσ := by
    intro i j hij
    let x := α.symm ((h i)⁻¹*h j)
    have he : n (i,x)=n (j,1) := by
      rw [hf i x,hf j 1,hij]
      simp [x,mul_assoc]
    exact congrArg Prod.fst (n.injective he)
  let σ : Equiv.Perm (Fin m) :=
    Equiv.ofBijective rawσ ⟨hσ,Finite.surjective_of_injective hσ⟩
  exact ⟨α,σ,h,hf⟩

lemma aut_sets {G : Type*} [Group G] {m : ℕ}
    (S : Fin m → Fin m → Set G) (n : Equiv.Perm (Fin m × G))
    (ha : IsAut S n) (α : G ≃* G) (σ : Equiv.Perm (Fin m)) (h : Fin m → G)
    (hf : ∀ i x, n (i,x)=(σ i,h i*α x)) :
    ∀ i j, S (σ i) (σ j)={t | ∃ s ∈ S i j, t=h j*α s*(h i)⁻¹} := by
  intro i j
  have hm (s : G) : s ∈ S i j ↔ h j*α s*(h i)⁻¹ ∈ S (σ i) (σ j) := by
    simpa [Arc,hf] using ha (i,1) (j,s)
  ext t
  change t ∈ S (σ i) (σ j) ↔ ∃ s ∈ S i j, t=h j*α s*(h i)⁻¹
  constructor
  · intro ht
    let s := α.symm ((h j)⁻¹*t*h i)
    have he : h j*α s*(h i)⁻¹=t := by simp [s,mul_assoc]
    refine ⟨s,(hm s).mpr ?_,he.symm⟩
    rw [he]
    exact ht
  · rintro ⟨s,hs,rfl⟩
    exact (hm s).mp hs

lemma affine_normalizes {G : Type*} [Group G] {m : ℕ}
    (n : Equiv.Perm (Fin m × G)) (α : G ≃* G)
    (σ : Equiv.Perm (Fin m)) (h : Fin m → G)
    (hf : ∀ i x, n (i,x)=(σ i,h i*α x)) : Normalizes m n := by
  have hc (g : G) : n*R m g*n⁻¹=R m (α g) := by
    have hm : n*R m g=R m (α g)*n := by
      apply Equiv.ext
      rintro ⟨i,x⟩
      simp [R,Equiv.Perm.mul_apply,hf,map_mul,mul_assoc]
    rw [hm]
    group
  intro p
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨α g,(hc g).symm⟩
  · rintro ⟨g,hg⟩
    refine ⟨α.symm g,?_⟩
    apply mul_left_cancel (a := n)
    apply mul_right_cancel (b := n⁻¹)
    rw [hc]
    simpa using hg

lemma affine_aut {G : Type*} [Group G] {m : ℕ}
    (S : Fin m → Fin m → Set G) (n : Equiv.Perm (Fin m × G))
    (α : G ≃* G) (σ : Equiv.Perm (Fin m)) (h : Fin m → G)
    (hf : ∀ i x, n (i,x)=(σ i,h i*α x))
    (hs : ∀ i j, S (σ i) (σ j)={t | ∃ s ∈ S i j, t=h j*α s*(h i)⁻¹}) : IsAut S n := by
  have hm (i j : Fin m) (t : G) :
      t ∈ S i j ↔ h j*α t*(h i)⁻¹ ∈ S (σ i) (σ j) := by
    rw [hs]
    change t ∈ S i j ↔ ∃ s ∈ S i j, h j*α t*(h i)⁻¹=h j*α s*(h i)⁻¹
    simp only [mul_right_cancel_iff,mul_left_cancel_iff,EmbeddingLike.apply_eq_iff_eq]
    simp
  rintro ⟨i,x⟩ ⟨j,y⟩
  simpa [Arc,hf,map_mul,map_inv,mul_inv_rev,mul_assoc] using hm i j (y*x⁻¹)


lemma zero_normalizes {G : Type*} [Group G]
    (n : Equiv.Perm (Fin 0 × G)) : Normalizes 0 n := by
  intro p
  constructor <;> intro hp
  · exact ⟨1,Subsingleton.elim _ _⟩
  · exact ⟨1,Subsingleton.elim _ _⟩

lemma full : ∀ (G : Type) [Group G] [Fintype G] (m : ℕ) (S : Fin m → Fin m → Set G),
    (∀ i, (1 : G) ∉ S i i) → ∀ n : Equiv.Perm (Fin m × G),
    (IsAut S n ∧ Normalizes m n) ↔
      ∃ α : G ≃* G, ∃ σ : Equiv.Perm (Fin m), ∃ h : Fin m → G,
        (∀ i x, n (i,x)=(σ i,h i*α x)) ∧
        ∀ i j, S (σ i) (σ j)={t | ∃ s ∈ S i j, t=h j*α s*(h i)⁻¹} := by
  classical
  intro G _ _ m S hloop n
  cases m with
  | zero =>
    constructor
    · intro hn
      refine ⟨MulEquiv.refl G,Equiv.refl (Fin 0),fun _ => 1,?_,?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
    · intro hf
      refine ⟨?_,zero_normalizes n⟩
      intro u v
      exact Fin.elim0 u.1
  | succ m =>
    constructor
    · rintro ⟨ha,hn⟩
      obtain ⟨α,σ,h,hf⟩ := normalizer_form ⟨0,Nat.succ_pos m⟩ n hn
      exact ⟨α,σ,h,hf,aut_sets S n ha α σ h hf⟩
    · rintro ⟨α,σ,h,hf,hs⟩
      exact ⟨affine_aut S n α σ h hf hs,affine_normalizes n α σ h hf⟩

end D8Cayley

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_00645.main := D8Cayley.full
