import OMAStatements.S_mo_324675
namespace OMA.X_mo_324675

open OMA.S_mo_324675

theorem dist_comm (a b : Pt) : sqDist a b = sqDist b a := by
  simp [sqDist, dot]
  ring

theorem dist_turn (a b : Pt) : sqDist (turn a) (turn b) = sqDist a b := by
  simp [sqDist, dot, turn]
  ring

theorem parallelogram {a b c d : Pt} {t u : ℝ} (hi : mix a c t = mix b d u)
    (hab : sqDist a b = sqDist c d) (hbc : sqDist b c = sqDist d a) :
    a + c = b + d := by
  let v := (a+c)-(b+d)
  have h₁ : dot v (c-a) = 0 := by
    dsimp [dot, sqDist, v] at hab hbc ⊢
    linear_combination (hbc - hab) / 2
  have h₂ : dot v (d-b) = 0 := by
    dsimp [dot, sqDist, v] at hab hbc ⊢
    linear_combination (hab + hbc) / 2
  have hv : v = (1 - 2*t) • (c-a) - (1 - 2*u) • (d-b) := by
    dsimp only [v, mix] at hi ⊢
    linear_combination (norm := module) (2 : ℝ) • hi
  have hz : dot v v = 0 := by
    calc
      dot v v = dot v ((1 - 2*t) • (c-a) - (1 - 2*u) • (d-b)) := congrArg (dot v) hv
      _ = (1-2*t) * dot v (c-a) - (1-2*u) * dot v (d-b) := by dsimp [dot]; ring
      _ = 0 := by rw [h₁, h₂]; ring
  have vz : v = 0 := by
    change v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2 = 0 at hz
    ext <;> dsimp <;> nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2]
  exact sub_eq_zero.mp vz

theorem length_obstruction {h p q x z : ℝ} (hh : 0 < h) (hp : p ≠ 0) (hx : x ≠ 0)
    (hz : x*z + h*q = 0)
    (hd : h*x-z*q-x^2+q^2 = 0)
    (hg : (x-h)^2 + (z+q)^2 - 4*(p^2+q^2) = 0) : False := by
  have hr : (x+h)*q^2 - x^2*(x-h) = 0 := by linear_combination x*hd + q*hz
  have hG : (x-h)^2*(x^2+q^2)-4*x^2*(p^2+q^2) = 0 := by
    linear_combination x^2*hg - (x*(z+q)+q*(x-h))*hz
  have hs : x+h ≠ 0 := by
    intro hs
    rw [hs, zero_mul, zero_sub, neg_eq_zero] at hr
    have hx' := (mul_eq_zero.mp hr).resolve_left (pow_ne_zero _ hx)
    linarith
  have hm : (-2*x^2*(x+h)) * (x*(x-h)+2*p^2) = 0 := by
    linear_combination (x+h)*hG - ((x-h)^2-4*x^2)*hr
  have hn := (mul_eq_zero.mp hm).resolve_left (by positivity : -2*x^2*(x+h) ≠ 0)
  have hneg : x*(x-h) < 0 := by nlinarith [sq_pos_of_ne_zero hp]
  rcases mul_neg_iff.mp hneg with ⟨hx', hxh⟩ | ⟨hx', hxh⟩
  · nlinarith [mul_nonneg (by linarith : 0 ≤ x+h) (sq_nonneg q),
      mul_neg_of_pos_of_neg (sq_pos_of_pos hx') hxh]
  · linarith

theorem impossible {h p q : ℝ} (hh : 0 < h) {W V R S : Pt}
    (hf : CubeFaces (-h,p,q) W (h,p,-q) R (turn (-h,p,q)) V (turn (h,p,-q)) S)
    (hs : (V = turn W ∧ S = turn R) ∨ (S = turn W ∧ R = turn V))
    {a b c : ℝ} (hne : ¬ (a = b ∧ c = b))
    (hWA : sqDist W (-h,p,q) = a) (hWV : sqDist W V = a)
    (hRB : sqDist R (h,p,-q) = c) (hSD : sqDist S (turn (-h,p,q)) = c)
    (hAD : sqDist (-h,p,q) (turn (-h,p,q)) = b) (hAR : sqDist (-h,p,q) R = b)
    (hWB : sqDist W (h,p,-q) = b) (hDV : sqDist (turn (-h,p,q)) V = b)
    (hES : sqDist (turn (h,p,-q)) S = b) : False := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [dist_turn, dist_comm, hWA] at hDV
    rw [dist_turn, dist_comm, hRB] at hES
    exact hne ⟨hDV,hES⟩
  rw [dist_turn, hWA] at hSD
  subst c
  have hab : a ≠ b := fun e => hne ⟨e,e⟩
  rcases hf with ⟨⟨⟨t, _, u, _, hi⟩, _, sign, hoff⟩, _, hleft, hfront, _, _⟩
  have hm := parallelogram hi
    ((dist_comm _ _).trans (hWA.trans ((dist_comm _ _).trans hRB).symm))
    (hWB.trans ((dist_comm _ _).trans hAR).symm)
  obtain ⟨x,y,z⟩ := W
  obtain ⟨x',y',z'⟩ := V
  have xe : x' = -x := by
    have := congrArg Prod.fst hm
    dsimp [turn] at this
    linarith
  have ye : y' = y-2*p := by
    have := congrArg (fun w : Pt => w.2.1) hm
    dsimp [turn] at this
    linarith
  have ze : z' = z := by
    have := congrArg (fun w : Pt => w.2.2) hm
    dsimp [turn] at this
    linarith
  subst x'
  subst y'
  subst z'
  have hL := hleft.2.1
  have hF := hfront.2.1
  have hD := hoff (turn (-h,p,q)) (by simp)
  have hE := hoff (turn (h,p,-q)) (by simp)
  dsimp [side,turn] at hL hF hD hE
  dsimp [sqDist,dot,turn] at hWV hAD hWA hWB
  have ha : a = 4*(x^2+p^2) := by linear_combination -hWV
  have hb : b = 4*(p^2+q^2) := by linear_combination -hAD
  have hd : h*x-z*q-x^2+q^2 = 0 := by linear_combination (hWA-hWB+ha-hb)/4
  have hp : p ≠ 0 := by
    intro e
    subst p
    linarith only [hD,hE]
  have hzp : p * (x*z+h*q) = 0 := by linear_combination -(hL+hF)/8
  have hz := (mul_eq_zero.mp hzp).resolve_left hp
  have hx : x ≠ 0 := by
    rintro rfl
    have hq : q = 0 := by simpa [hh.ne'] using hz
    exact hab (by rw [ha,hb,hq]; ring)
  have hq : q ≠ 0 := by
    rintro rfl
    have he : z = 0 := by simpa [hx] using hz
    subst z
    simpa using hD
  have hY : q*x*(y-p) = 0 := by linear_combination (hL-hF)/8
  have hyp := (mul_eq_zero.mp hY).resolve_left (mul_ne_zero hq hx)
  have hy : y = p := sub_eq_zero.mp hyp
  subst y
  exact length_obstruction hh hp hx hz hd (by linear_combination hWB+hb)

end OMA.X_mo_324675

open OMA.S_mo_324675 OMA.X_mo_324675 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_324675.main) := by
  rintro ⟨h,p,q,hh,W,V,R,S,hf,hs,a,b,c,hne,hWA,hWV,_,hRB,_,hSD,hAD,_,hAR,hWB,hDV,hES⟩
  exact impossible hh hf hs hne hWA hWV hRB hSD hAD hAR hWB hDV hES
