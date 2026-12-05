import OMAStatements.S_arxiv_1803_10224
import Mathlib
open Filter Asymptotics
open scoped Topology
namespace Work
lemma sqrt_square (z : ℂ) : (z ^ (1/2 : ℂ)) ^ 2 = z := by
  first
  | rw [← Complex.cpow_nat_mul]; norm_num
  | rw [← Complex.cpow_mul_nat]; norm_num
lemma xp (t p q : ℂ) (ht : t ≠ 0) (hp : 1+p ≠ 0)
    (hh : p^2=1-q/t) : (1-p)/2=q/(2*t*(1+p)) := by
  field_simp at hh ⊢
  first | linear_combination -hh | linear_combination -2*hh | grind
lemma rem (t p q a : ℂ) (ht : t ≠ 0) (hp : 1+p ≠ 0)
    (hh : p^2=1-q/t) (htt : t=1+q*a) :
    q/(2*t*(1+p))-q/4 = (1/(4*t^2*(1+p)^2)-a/(4*t))*q^2 := by
  field_simp at hh ⊢
  first
  | linear_combination -q*hh - q*t*(1+p)^2*htt
  | grind
lemma poly (t p q d : ℂ) (ht : t ≠ 0) (hq : q ≠ 0)
    (hh : p^2=1-q/t) :
    4*(d*t/q)*((1-p)/2)*(1-(1-p)/2)=d := by
  field_simp at hh ⊢
  first | linear_combination -d*hh | grind

lemma relation (j d z r s : ℂ) (hr : r^2=j-d) (hs : s^2=j)
    (hz : z-1 ≠ 0) (hrs : r+s ≠ 0)
    (he : z/(z-1)=(r-s)/(r+s)) : 4*j*z*(1-z)=d := by
  have h := (div_eq_div_iff hz hrs).mp he
  have hh : r = (1-2*z)*s := by linear_combination h
  rw [hh] at hr
  rw [mul_pow, hs] at hr
  linear_combination -hr
end Work

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_10224.main := by
  intro j A d hd hA hj
  let F := 𝓝[≠] (0 : ℂ)
  let t : ℂ → ℂ := fun q => 1 + q*A q
  let p : ℂ → ℂ := fun q => (1-q/t q) ^ (1/2 : ℂ)
  let x : ℂ → ℂ := fun q => (1-p q)/2
  let s : ℂ → ℂ := fun q => (j q) ^ (1/2 : ℂ)
  let r : ℂ → ℂ := fun q => p q*s q
  have hq : Tendsto (fun q : ℂ => q) F (𝓝 0) := nhdsWithin_le_nhds
  have ha : Tendsto A F (𝓝 (A 0)) := hA.tendsto.mono_left nhdsWithin_le_nhds
  have ht : Tendsto t F (𝓝 1) := by
    simpa [t] using tendsto_const_nhds.add (hq.mul ha)
  have hu : Tendsto (fun q => 1-q/t q) F (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hq.div ht (by norm_num))
  have hp : Tendsto p F (𝓝 1) := by
    have hc : ContinuousAt (fun z : ℂ => z ^ (1/2 : ℂ)) 1 := by
      first
      | fun_prop (disch := norm_num [Complex.slitPlane])
      | exact continuousAt_id.cpow continuousAt_const (by norm_num [Complex.slitPlane])
      | exact (Complex.continuousAt_cpow (by norm_num [Complex.slitPlane])).comp
          (continuousAt_id.prodMk continuousAt_const)
      | apply?
    simpa [p, Function.comp_def] using hc.tendsto.comp hu
  have hx : Tendsto x F (𝓝 0) := by
    simpa [x] using ((tendsto_const_nhds (x := (1 : ℂ))).sub hp).div_const (2 : ℂ)
  have ht0 : ∀ᶠ q in F, t q ≠ 0 := ht.eventually_ne (by norm_num)
  have hp0 : ∀ᶠ q in F, 1+p q ≠ 0 := by
    have hh : Tendsto (fun q => 1+p q) F (𝓝 (2 : ℂ)) := by
      convert (tendsto_const_nhds (x := (1 : ℂ))).add hp using 1 <;> norm_num
    exact hh.eventually_ne (by norm_num)
  have hq0 : ∀ᶠ q in F, q ≠ 0 := by
    exact eventually_mem_nhdsWithin
  have hps (q : ℂ) : p q ^ 2 = 1-q/t q := Work.sqrt_square _
  have hss (q : ℂ) : s q ^ 2 = j q := Work.sqrt_square _
  have hjt : ∀ᶠ q in F, j q = d*t q/q := by
    filter_upwards [hj, hq0] with q hj hq
    rw [hj]
    dsimp [t]
    field_simp
    <;> ring
  have hj0 : ∀ᶠ q in F, j q ≠ 0 := by
    filter_upwards [hjt, ht0, hq0] with q he ht hq
    rw [he]
    exact div_ne_zero (mul_ne_zero hd ht) hq
  have hxp : ∀ᶠ q in F, x q = q/(2*t q*(1+p q)) := by
    filter_upwards [ht0, hp0] with q ht hp
    exact Work.xp (t q) (p q) q ht hp (hps q)
  let c : ℂ → ℂ := fun q => 1/(4*(t q)^2*(1+p q)^2)-A q/(4*t q)
  have hc : Tendsto c F (𝓝 (1/16-A 0/4)) := by
    have hh := ((tendsto_const_nhds (x := (1 : ℂ))).div
      (((tendsto_const_nhds (x := (4 : ℂ))).mul (ht.pow 2)).mul
        (((tendsto_const_nhds (x := (1 : ℂ))).add hp).pow 2)) (by norm_num : (4:ℂ)*1^2*(1+1)^2 ≠ 0)).sub
      (ha.div ((tendsto_const_nhds (x := (4 : ℂ))).mul ht) (by norm_num : (4:ℂ)*1 ≠ 0))
    convert hh using 1 <;> norm_num [c]
  have hrem : ∀ᶠ q in F, x q-q/4 = c q*q^2 := by
    filter_upwards [ht0, hp0, hxp] with q ht hp hxq
    rw [hxq]
    exact Work.rem (t q) (p q) q (A q) ht hp (hps q) rfl
  refine ⟨x,r,s,?_,?_,?_⟩
  · have hb : c =O[F] (fun _ => (1 : ℂ)) := by
      refine isBigO_iff.mpr ⟨‖(1/16-A 0/4 : ℂ)‖ + 1, ?_⟩
      have hb := hc.norm.eventually (Iio_mem_nhds (lt_add_one ‖(1/16-A 0/4 : ℂ)‖))
      filter_upwards [hb] with q h
      simpa only [norm_one, mul_one] using le_of_lt h
    have hh := hb.mul (isBigO_refl (fun q : ℂ => q^2) F)
    simp only [one_mul] at hh
    exact hh.congr' (Filter.EventuallyEq.symm hrem) Filter.EventuallyEq.rfl
  · filter_upwards [hjt, hj0, ht0, hp0, hq0,
      hx.eventually_ne (by norm_num : (0:ℂ) ≠ 1)] with q hjt hj0 ht hp hq hx1
    have hs0 : s q ≠ 0 := by
      intro he
      have hh := hss q
      rw [he] at hh
      simp at hh
      exact hj0 hh.symm
    have hr : r q^2 = j q-d := by
      dsimp [r]
      rw [mul_pow, hps, hss, hjt]
      field_simp
      <;> ring
    have hz : x q-1 ≠ 0 := sub_ne_zero.mpr hx1
    have hrs : r q+s q ≠ 0 := by
      dsimp [r]
      rw [← add_one_mul]
      exact mul_ne_zero (by simpa [add_comm] using hp) hs0
    refine ⟨hr,hss q,hz,hrs,?_⟩
    apply (div_eq_div_iff hz hrs).mpr
    dsimp [x,r]
    ring
  · intro y r' s' hy he
    have hn : ∀ᶠ q in F, 1-y q-x q ≠ 0 := by
      have hh : Tendsto (fun q => 1-y q-x q) F (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub hy).sub hx
      exact hh.eventually_ne (by norm_num)
    have hxx : ∀ᶠ q in F, 4*j q*x q*(1-x q)=d := by
      filter_upwards [hjt, ht0, hq0] with q hjt ht hq
      rw [hjt]
      exact Work.poly (t q) (p q) q d ht hq (hps q)
    filter_upwards [he, hxx, hj0, hn] with q he hxx hj0 hn
    obtain ⟨hr,hs,hz,hrs,he⟩ := he
    have hyy := Work.relation (j q) d (y q) (r' q) (s' q) hr hs hz hrs he
    have hh : (4*j q)*(y q-x q)*(1-y q-x q)=0 := by
      linear_combination hyy-hxx
    have hyx : y q-x q=0 := (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hn)).resolve_left
      (mul_ne_zero (by norm_num) hj0)
    exact sub_eq_zero.mp hyx
