import OMAStatements.S_mo_136247
namespace RealCyclotomic
noncomputable def A (t : ℂ) := Algebra.adjoin ℤ ({t} : Set ℂ)

lemma real_mem {t x : ℂ} (ht : t.im = 0) (hx : x ∈ A t) : x.im = 0 := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy => simpa only [Set.mem_singleton_iff.mp hy] using ht
  | algebraMap r => simp
  | add x y hx hy ihx ihy => simp [Complex.add_im,ihx,ihy]
  | mul x y hx hy ihx ihy => simp [Complex.mul_im,ihx,ihy]

lemma decompose (z : ℂ) (hz : z ≠ 0) {x : ℂ}
    (hx : x ∈ Algebra.adjoin ℤ ({z} : Set ℂ)) :
    ∃ a b : ℂ, a ∈ A (z+z⁻¹) ∧ b ∈ A (z+z⁻¹) ∧ x = a+z*b := by
  let t := z+z⁻¹
  have ht : t ∈ A t := Algebra.subset_adjoin (by simp)
  have hq : z^2 = t*z-1 := by dsimp [t]; rw [add_mul,inv_mul_cancel₀ hz]; ring
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨0,1,(A t).zero_mem,(A t).one_mem,by ring⟩
  | algebraMap r =>
    exact ⟨algebraMap ℤ ℂ r,0,(A t).algebraMap_mem r,(A t).zero_mem,by ring⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨a,b,ha,hb,he⟩ := ihx
    obtain ⟨c,d,hc,hd,hf⟩ := ihy
    refine ⟨a+c,b+d,(A t).add_mem ha hc,(A t).add_mem hb hd,?_⟩
    rw [he,hf]
    ring
  | mul x y hx hy ihx ihy =>
    obtain ⟨a,b,ha,hb,he⟩ := ihx
    obtain ⟨c,d,hc,hd,hf⟩ := ihy
    refine ⟨a*c-b*d,a*d+b*c+t*b*d,(A t).sub_mem ((A t).mul_mem ha hc) ((A t).mul_mem hb hd),
      (A t).add_mem ((A t).add_mem ((A t).mul_mem ha hd) ((A t).mul_mem hb hc))
        ((A t).mul_mem ((A t).mul_mem ht hb) hd),?_⟩
    rw [he,hf]
    calc
      (a+z*b)*(c+z*d) = a*c+z*(a*d+b*c)+z^2*(b*d) := by ring
      _ = (a*c-b*d)+z*(a*d+b*c+t*b*d) := by rw [hq]; ring

lemma real_unit (z : ℂ) (hn : ‖z‖ = 1) (hi : z.im = 0) : z=1 ∨ z= -1 := by
  have hs : z.re^2 = 1 := by nlinarith [Complex.sq_norm_sub_sq_im z]
  rcases sq_eq_one_iff.mp hs with h | h
  · left; apply Complex.ext <;> simp [h,hi]
  · right; apply Complex.ext <;> simp [h,hi]

lemma real_part (n : ℕ) (hn : 0<n) (z : ℂ) (hz : IsPrimitiveRoot z n) (x : ℂ) :
    (x ∈ Algebra.adjoin ℤ ({z} : Set ℂ) ∧ x.im=0) ↔ x ∈ A (z+z⁻¹) := by
  have hnorm : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by omega)
  have hz0 : z≠0 := by intro h; simpa [h] using hnorm
  have ht : (z+z⁻¹).im = 0 := by rw [Complex.inv_eq_conj hnorm]; simp
  constructor
  · rintro ⟨hx,hi⟩
    by_cases hzi : z.im=0
    · have hzm : z ∈ A (z+z⁻¹) := by
        rcases real_unit z hnorm hzi with h | h
        · rw [h]; exact (A _).one_mem
        · rw [h]; exact (A _).neg_mem (A _).one_mem
      have hsub : Algebra.adjoin ℤ ({z} : Set ℂ) ≤ A (z+z⁻¹) :=
        Algebra.adjoin_le fun y hy => (Set.mem_singleton_iff.mp hy) ▸ hzm
      exact hsub hx
    · obtain ⟨a,b,ha,hb,he⟩ := decompose z hz0 hx
      have hai := real_mem ht ha
      have hbi := real_mem ht hb
      have hprod : z.im*b.re=0 := by
        rw [he,Complex.add_im,Complex.mul_im,hai,hbi] at hi
        simpa using hi
      have hbr : b.re=0 := (mul_eq_zero.mp hprod).resolve_left hzi
      have hb0 : b=0 := Complex.ext hbr hbi
      rw [he,hb0,mul_zero,add_zero]
      exact ha
  · intro hx
    have hi : z⁻¹ ∈ Algebra.adjoin ℤ ({z} : Set ℂ) := by
      have he : z^(n-1)=z⁻¹ := by
        apply mul_right_cancel₀ hz0
        rw [← pow_succ,Nat.sub_add_cancel (by omega : 1≤n),hz.pow_eq_one,inv_mul_cancel₀ hz0]
      rw [← he]
      exact (Algebra.adjoin ℤ ({z} : Set ℂ)).pow_mem (Algebra.subset_adjoin (by simp)) _
    have hsub : A (z+z⁻¹) ≤ Algebra.adjoin ℤ ({z} : Set ℂ) :=
      Algebra.adjoin_le fun y hy => (Set.mem_singleton_iff.mp hy) ▸
        (Algebra.adjoin ℤ ({z} : Set ℂ)).add_mem (Algebra.subset_adjoin (by simp)) hi
    exact ⟨hsub hx,real_mem ht hx⟩
end RealCyclotomic
theorem OMA.solution : type_of% @OMA.S_mo_136247.main := by
  exact RealCyclotomic.real_part

