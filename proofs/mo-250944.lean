import OMAStatements.S_mo_250944
import Mathlib

open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_250944.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro X _ _ E
    constructor
    · rintro ⟨x,hx,H⟩
      let f : E × ℝ →ₗ[ℝ] X := E.subtype.comp (LinearMap.fst _ _ _) + (LinearMap.snd ℝ E ℝ).smulRight x
      have hf (p : E × ℝ) : f p = p.1.val + p.2 • x := rfl
      have inj : Function.Injective f := by
        apply LinearMap.ker_eq_bot.mp
        apply le_antisymm _ bot_le
        intro p hp
        change f p = 0 at hp
        have h := H _ p.1.property p.2
        rw [← hf, hp, norm_zero] at h
        have hy := norm_le_zero_iff.mp h
        rw [hf,hy,zero_add,smul_eq_zero] at hp
        have hx' : x ≠ 0 := fun e => hx (e ▸ E.zero_mem)
        exact Prod.ext (Subtype.ext hy) (hp.resolve_right hx')
      let e := LinearEquiv.ofInjective f inj
      have inc : E ≤ LinearMap.range f := by
        intro y hy
        exact ⟨(⟨y,hy⟩,0), by simp [hf]⟩
      refine ⟨_,inc,?_,(LinearMap.fst ℝ E ℝ).comp e.symm.toLinearMap,?_,?_⟩
      · intro he
        apply hx
        rw [← he]
        exact ⟨(0,1),by simp [hf]⟩
      · intro y
        have eqn : Submodule.inclusion inc y = e (y,0) := by
          apply Subtype.ext
          change y.val = f (y, 0)
          simp [hf]
        simp [eqn]
      · intro z
        obtain ⟨p,rfl⟩ := e.surjective z
        have hp : ((LinearMap.fst ℝ E ℝ).comp e.symm.toLinearMap) (e p) = p.1 := by simp
        rw [hp]
        change ‖p.1‖ ≤ ‖f p‖
        exact H _ p.1.property p.2
    · rintro ⟨F,inc,hn,P,hP,hc⟩
      obtain ⟨u,hu,hu'⟩ := SetLike.exists_of_lt (lt_of_le_of_ne inc (Ne.symm hn))
      let z : F := ⟨u,hu⟩
      let I := Submodule.inclusion inc
      let w := z - I (P z)
      have hw : P w = 0 := by simp [w,I,hP]
      refine ⟨w.val,?_,?_⟩
      · intro h
        exact hu' (show u ∈ E from by simpa [w,I,z] using E.add_mem h (P z).property)
      · intro y hy a
        let v : E := ⟨y,hy⟩
        have h := hc (I v + a • w)
        simpa [map_add,map_smul,hw,I,hP,v] using h
  · intro X _ _ E _ hE
    have h : Eᗮ ≠ ⊥ := by simpa using hE
    obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    refine ⟨x,fun he => hne (inner_self_eq_zero.mp (hx x he)),?_⟩
    intro y hy a
    have horth := E.orthogonal.smul_mem a hx
    have eqn := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y (a • x) (horth y hy)
    nlinarith [norm_nonneg (y+a • x),sq_nonneg ‖a • x‖]
  · rintro ⟨x,hx,H⟩
    apply hx
    funext i
    change x i = 0
    by_contra hn
    let M := ‖x‖ + 1
    have hm : 0 < M := by dsimp [M]; positivity
    let y : Fin 3 → ℝ := fun j => if j = i then 2*M else -M
    have hs : ∑ j, y j = 0 := by fin_cases i <;> simp [y,Fin.sum_univ_three] <;> ring
    let a : ℝ := if x i > 0 then -1 else 1
    have ha : |a| = 1 := by dsimp [a]; split <;> norm_num
    have hh := H y hs a
    have lb := norm_le_pi_norm y i
    have ub : ‖y+a • x‖ < 2*M := by
      apply (pi_norm_lt_iff (by positivity : 0 < 2*M)).2
      intro j
      have b := norm_le_pi_norm x j
      have b' : |a*x j| < M := by rw [abs_mul,ha,one_mul]; exact lt_of_le_of_lt b (by dsimp [M]; linarith)
      change |y j + a*x j| < 2*M
      by_cases e : j = i
      · subst j
        have neg : a*x i < 0 := by dsimp [a]; split <;> rename_i h <;> simp <;> grind
        simp only [y,if_pos rfl]
        rw [abs_lt] at b' ⊢
        constructor <;> linarith
      · simp only [y,if_neg e]
        rw [abs_lt] at b' ⊢
        constructor <;> linarith
    change |y i| ≤ _ at lb
    simp [y,abs_of_pos hm] at lb
    linarith
