import OMAStatements.S_mo_455514

namespace OMA.S_mo_455514

private theorem normSq_nonneg (y : Vec3) : 0 ≤ normSq y := by
  unfold normSq dot3
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

private theorem denom_pos (y : Vec3) : 0 < 1 + normSq y := by
  linarith [normSq_nonneg y]

private theorem normSq_first (x : Vec4) (hx : sphere x) : normSq x.1 = 1 - x.2 ^ 2 := by
  unfold sphere dot4 at hx
  unfold normSq
  nlinarith

private theorem inverse_unit (y : Vec3) : sphere (inverseStereo y) := by
  have hd := (denom_pos y).ne'
  have hfirst : normSq (inverseStereo y).1 = 4 * normSq y / (1 + normSq y) ^ 2 := by
    change normSq (fun i => 2 * y i / (1 + normSq y)) = _
    unfold normSq at *
    unfold dot3 at *
    field_simp [hd] <;> ring
  change normSq (inverseStereo y).1 + ((normSq y - 1) / (1 + normSq y)) *
    ((normSq y - 1) / (1 + normSq y)) = 1
  rw [hfirst]
  field_simp [hd] <;> ring

private theorem inverse_north (y : Vec3) : (inverseStereo y).2 ≠ 1 := by
  change (normSq y - 1) / (1 + normSq y) ≠ 1
  intro he
  have h := (div_eq_iff (denom_pos y).ne').1 he
  linarith

private theorem stereo_inverse (y : Vec3) : stereo (inverseStereo y) = y := by
  funext i
  change (2 * y i / (1 + normSq y)) / (1 - (normSq y - 1) / (1 + normSq y)) = y i
  have hd := (denom_pos y).ne'
  have h : 1 - (normSq y - 1) / (1 + normSq y) = 2 / (1 + normSq y) := by
    field_simp [hd] <;> ring
  rw [h]
  field_simp [hd] <;> ring

private theorem inverse_stereo (x : Vec4) (hx : sphere x) (hn : x.2 ≠ 1) :
    inverseStereo (stereo x) = x := by
  have hd : 1 - x.2 ≠ 0 := sub_ne_zero.mpr hn.symm
  have hst : normSq (stereo x) = normSq x.1 / (1 - x.2) ^ 2 := by
    unfold normSq dot3 stereo
    field_simp [hd] <;> ring
  have hratio : normSq (stereo x) = (1 + x.2) / (1 - x.2) := by
    rw [hst, normSq_first x hx]
    field_simp [hd] <;> ring
  have hplus : 1 + normSq (stereo x) = 2 / (1 - x.2) := by
    rw [hratio]
    field_simp [hd] <;> ring
  apply Prod.ext
  · funext i
    change (2 * (x.1 i / (1 - x.2))) / (1 + normSq (stereo x)) = x.1 i
    rw [hplus]
    field_simp [hd] <;> ring
  · change (normSq (stereo x) - 1) / (1 + normSq (stereo x)) = x.2
    rw [hplus, hratio]
    field_simp [hd] <;> ring

private theorem stereo_image (P : Vec4 → Prop) (y : Vec3) :
    y ∈ stereo '' {x | sphere x ∧ x.2 ≠ 1 ∧ P x} ↔ P (inverseStereo y) := by
  constructor
  · rintro ⟨x, ⟨hx, hn, he⟩, rfl⟩
    simpa only [inverse_stereo x hx hn] using he
  · intro hy
    exact ⟨inverseStereo y, ⟨inverse_unit y, inverse_north y, hy⟩, stereo_inverse y⟩

private theorem unit_dot_bounds (p x : Vec4) (hp : sphere p) (hx : sphere x) :
    -1 ≤ dot4 p x ∧ dot4 p x ≤ 1 := by
  unfold sphere at hp hx
  unfold dot4 dot3 at hp hx ⊢
  constructor
  · nlinarith [sq_nonneg (p.1 0 + x.1 0), sq_nonneg (p.1 1 + x.1 1),
      sq_nonneg (p.1 2 + x.1 2), sq_nonneg (p.2 + x.2)]
  · nlinarith [sq_nonneg (p.1 0 - x.1 0), sq_nonneg (p.1 1 - x.1 1),
      sq_nonneg (p.1 2 - x.1 2), sq_nonneg (p.2 - x.2)]

private theorem distance_iff (p x : Vec4) (hp : sphere p) (hx : sphere x)
    (ε : ℝ) (he : 0 ≤ ε) (he' : ε ≤ Real.pi) :
    sphereDist p x ≤ ε ↔ Real.cos ε ≤ dot4 p x := by
  obtain ⟨hlo, hhi⟩ := unit_dot_bounds p x hp hx
  have hcos := Real.cos_arccos hlo hhi
  have hm : sphereDist p x ∈ Set.Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hm' : ε ∈ Set.Icc 0 Real.pi := ⟨he, he'⟩
  constructor
  · intro h
    simpa only [sphereDist, hcos] using Real.antitoneOn_cos hm hm' h
  · intro h
    by_contra hh
    have hlt := Real.strictAntiOn_cos hm' hm (lt_of_not_ge hh)
    exact (not_lt_of_ge h) (by simpa only [sphereDist, hcos] using hlt)

private theorem chord_pos (a b : Vec4) (hn : dot4 a a = dot4 b b)
    (ha : 0 < dot4 a a) (hab : b ≠ opposite a) (t : ℝ) : 0 < dot4 (chord a b t) (chord a b t) := by
  by_contra ht
  have ht' := le_of_not_gt ht
  let q := chord a b t
  change dot4 q q ≤ 0 at ht'
  unfold dot4 dot3 at ht'
  have h0 : q.1 0 = 0 := by
    nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2), sq_nonneg q.2]
  have h1 : q.1 1 = 0 := by
    nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 2), sq_nonneg q.2]
  have h2 : q.1 2 = 0 := by
    nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1), sq_nonneg q.2]
  have h3 : q.2 = 0 := by
    nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1), sq_nonneg (q.1 2)]
  have hf (i : Fin 3) : (1 - t) * a.1 i = -(t * b.1 i) := by
    have hh : q.1 i = 0 := by fin_cases i <;> assumption
    change (1 - t) * a.1 i + t * b.1 i = 0 at hh
    linarith
  have hf3 : (1 - t) * a.2 = -(t * b.2) := by
    change (1 - t) * a.2 + t * b.2 = 0 at h3
    linarith
  have hb : (1 - t) ^ 2 * dot4 a a = t ^ 2 * dot4 b b := by
    calc
      _ = ((1 - t) * a.1 0) ^ 2 + ((1 - t) * a.1 1) ^ 2 +
          ((1 - t) * a.1 2) ^ 2 + ((1 - t) * a.2) ^ 2 := by unfold dot4 dot3; ring
      _ = _ := by rw [hf 0, hf 1, hf 2, hf3]; unfold dot4 dot3; ring
  rw [← hn] at hb
  have he : ((1 - t) ^ 2 - t ^ 2) * dot4 a a = 0 := by linear_combination hb
  have hc := (mul_eq_zero.mp he).resolve_right ha.ne'
  have heq : t = 1 / 2 := by nlinarith
  apply hab
  apply Prod.ext
  · funext i
    change b.1 i = -a.1 i
    have hh := hf i
    rw [heq] at hh
    linarith
  · change b.2 = -a.2
    rw [heq] at hf3
    linarith

private theorem radial_unit (q : Vec4) (hq : 0 < dot4 q q) : sphere (radial q) := by
  have hs := (Real.sqrt_pos.2 hq).ne'
  have hr := Real.sq_sqrt hq.le
  change dot4 (radial q) (radial q) = 1
  calc
    _ = dot4 q q / (Real.sqrt (dot4 q q)) ^ 2 := by
      unfold radial dot4 dot3 at *
      field_simp [hs] <;> ring
    _ = 1 := by rw [hr, div_self hq.ne']

private theorem dot_inverse (p : Vec4) (y : Vec3) :
    (1 + normSq y) * dot4 p (inverseStereo y) =
      2 * dot3 p.1 y + p.2 * (normSq y - 1) := by
  have hy := (denom_pos y).ne'
  unfold dot4 inverseStereo dot3
  dsimp only
  field_simp [hy] <;> ring

private theorem ball_expand (p : Vec4) (y : Vec3) (c : ℝ) (hd : c - p.2 ≠ 0) :
    distSq y (ballCenter p c) = normSq y - 2 * dot3 p.1 y / (c - p.2) +
      normSq p.1 / (c - p.2) ^ 2 := by
  unfold distSq normSq dot3 ballCenter
  field_simp [hd] <;> ring

private theorem ball_balance (p : Vec4) (y : Vec3) (c : ℝ) (hp : sphere p) (hc : p.2 < c) :
    (1 + normSq y) * (dot4 p (inverseStereo y) - c) =
      (c - p.2) * (ballRadiusSq p c - distSq y (ballCenter p c)) := by
  have hd := (sub_pos.mpr hc).ne'
  calc
    _ = (1 + normSq y) * dot4 p (inverseStereo y) - (1 + normSq y) * c := by ring
    _ = _ := by
      rw [dot_inverse p y, ball_expand p y c hd, normSq_first p hp]
      unfold ballRadiusSq
      field_simp [hd] <;> ring

private theorem ball_iff (p : Vec4) (y : Vec3) (c : ℝ) (hp : sphere p) (hc : p.2 < c) :
    c ≤ dot4 p (inverseStereo y) ↔ distSq y (ballCenter p c) ≤ ballRadiusSq p c := by
  have h := ball_balance p y c hp hc
  constructor
  · intro hh
    have hpos := mul_nonneg (denom_pos y).le (sub_nonneg.2 hh)
    rw [h] at hpos
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right hpos (sub_pos.2 hc))
  · intro hh
    have hpos := mul_nonneg (sub_pos.2 hc).le (sub_nonneg.2 hh)
    rw [← h] at hpos
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right hpos (denom_pos y))

private theorem ball_eq (p : Vec4) (y : Vec3) (c : ℝ) (hp : sphere p) (hc : p.2 < c) :
    dot4 p (inverseStereo y) = c ↔ distSq y (ballCenter p c) = ballRadiusSq p c := by
  have hd := (sub_pos.mpr hc).ne'
  have hy := (denom_pos y).ne'
  have h := ball_balance p y c hp hc
  constructor
  · intro he
    rw [he, sub_self, mul_zero] at h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hd)).symm
  · intro he
    rw [he, sub_self, mul_zero] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hy)

private theorem shift_dist (y z n : Vec3) (s : ℝ) :
    distSq y (fun i => z i - s * n i) =
      distSq y z + 2 * s * (dot3 n y - dot3 n z) + s ^ 2 * normSq n := by
  unfold distSq normSq dot3
  ring

set_option maxHeartbeats 1200000 in
private theorem section_formula (p v : Vec4) (c : ℝ) (hp : sphere p) (hv : sphere v)
    (hpv : dot4 p v = 0) (hc : p.2 < c) (hc0 : -1 < c) (hc1 : c < 1) :
      0 < normSq (sectionNormal p v c) ∧ 0 < sectionRadiusSq p v c ∧
      dot3 (sectionNormal p v c) (sectionCenter p v c) = c * v.2 ∧
      stereo '' {x | sphere x ∧ x.2 ≠ 1 ∧ dot4 p x = c ∧ dot4 v x = 0} =
        {y | dot3 (sectionNormal p v c) y = c * v.2 ∧
          distSq y (sectionCenter p v c) = sectionRadiusSq p v c} := by
  have hd := sub_pos.mpr hc
  have hs : 0 < 1 - c ^ 2 := by nlinarith [mul_pos (sub_pos.2 hc1) (by linarith : 0 < 1 + c)]
  have hab : dot3 p.1 v.1 = -(p.2 * v.2) := by unfold dot4 at hpv; linarith
  have lab : dot3 v.1 p.1 = dot3 p.1 v.1 := by unfold dot3; ring
  have hnorm : normSq (sectionNormal p v c) = (c - p.2) ^ 2 + v.2 ^ 2 * (1 - c ^ 2) := by
    calc
      _ = (c - p.2) ^ 2 * normSq v.1 + 2 * (c - p.2) * v.2 * dot3 p.1 v.1 +
          v.2 ^ 2 * normSq p.1 := by unfold normSq sectionNormal dot3; ring
      _ = _ := by rw [normSq_first p hp, normSq_first v hv, hab]; ring
  have hn : 0 < normSq (sectionNormal p v c) := by
    rw [hnorm]
    positivity
  have hcCenter : dot3 (sectionNormal p v c) (ballCenter p c) =
      c * v.2 + v.2 * (1 - c ^ 2) / (c - p.2) := by
    calc
      _ = dot3 v.1 p.1 + v.2 * normSq p.1 / (c - p.2) := by
        unfold sectionNormal ballCenter normSq dot3
        field_simp [hd.ne'] <;> ring
      _ = _ := by
        rw [lab, hab, normSq_first p hp]
        field_simp [hd.ne'] <;> ring
  refine ⟨hn, div_pos hs hn, ?_, ?_⟩
  · calc
      _ = dot3 (sectionNormal p v c) (ballCenter p c) -
          (v.2 * (1 - c ^ 2) / ((c - p.2) * normSq (sectionNormal p v c))) *
            normSq (sectionNormal p v c) := by unfold sectionCenter normSq dot3; ring
      _ = _ := by rw [hcCenter]; field_simp [hd.ne', hn.ne'] <;> ring
  ext y
  rw [stereo_image (fun x => dot4 p x = c ∧ dot4 v x = 0) y]
  change (dot4 p (inverseStereo y) = c ∧ dot4 v (inverseStereo y) = 0) ↔
    (dot3 (sectionNormal p v c) y = c * v.2 ∧
      distSq y (sectionCenter p v c) = sectionRadiusSq p v c)
  have plane_iff (hy : dot4 p (inverseStereo y) = c) :
      dot4 v (inverseStereo y) = 0 ↔ dot3 (sectionNormal p v c) y = c * v.2 := by
    have hpoly : 2 * dot3 p.1 y - (c - p.2) * normSq y - (c + p.2) = 0 := by
      have h := dot_inverse p y
      rw [hy] at h
      linear_combination -h
    have hlin : dot3 (sectionNormal p v c) y = (c - p.2) * dot3 v.1 y + v.2 * dot3 p.1 y := by
      unfold sectionNormal dot3
      ring
    have he : (c - p.2) * ((1 + normSq y) * dot4 v (inverseStereo y)) =
        2 * (dot3 (sectionNormal p v c) y - c * v.2) := by
      rw [dot_inverse v y, hlin]
      linear_combination -v.2 * hpoly
    constructor
    · intro h
      rw [h, mul_zero, mul_zero] at he
      linarith
    · intro h
      rw [h, sub_self, mul_zero] at he
      exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hd.ne')).resolve_left (denom_pos y).ne'
  have radius_iff (hy : dot3 (sectionNormal p v c) y = c * v.2) :
      distSq y (ballCenter p c) = ballRadiusSq p c ↔
        distSq y (sectionCenter p v c) = sectionRadiusSq p v c := by
    let s := v.2 * (1 - c ^ 2) / ((c - p.2) * normSq (sectionNormal p v c))
    have he : distSq y (sectionCenter p v c) = distSq y (ballCenter p c) +
        2 * s * (dot3 (sectionNormal p v c) y -
          dot3 (sectionNormal p v c) (ballCenter p c)) + s ^ 2 * normSq (sectionNormal p v c) :=
      shift_dist y (ballCenter p c) (sectionNormal p v c) s
    rw [hy, hcCenter] at he
    have he' : distSq y (sectionCenter p v c) = distSq y (ballCenter p c) -
        v.2 ^ 2 * (1 - c ^ 2) ^ 2 / ((c - p.2) ^ 2 * normSq (sectionNormal p v c)) := by
      rw [he]
      unfold s
      field_simp [hd.ne', hn.ne'] <;> ring
    have hrad : ballRadiusSq p c -
        v.2 ^ 2 * (1 - c ^ 2) ^ 2 / ((c - p.2) ^ 2 * normSq (sectionNormal p v c)) =
          sectionRadiusSq p v c := by
      unfold ballRadiusSq sectionRadiusSq
      rw [hnorm]
      have hden : (c - p.2) ^ 2 + v.2 ^ 2 * (1 - c ^ 2) ≠ 0 := hnorm ▸ hn.ne'
      field_simp [hd.ne', hden] <;> ring
    rw [he', ← hrad]
    constructor <;> intro hh <;> linarith
  constructor
  · rintro ⟨hy, hvy⟩
    have hy' := (plane_iff hy).1 hvy
    exact ⟨hy', (radius_iff hy').1 ((ball_eq p y c hp hc).1 hy)⟩
  · rintro ⟨hy, hr⟩
    have hy' := (ball_eq p y c hp hc).2 ((radius_iff hy).2 hr)
    exact ⟨hy', (plane_iff hy').2 hy⟩

private theorem solve : type_of% @OMA.S_mo_455514.main := by
  refine ⟨?_, section_formula⟩
  intro a b hab hpos hne
  have hu (t : ℝ) : sphere (edge a b t) := radial_unit _ (chord_pos a b hab hpos hne t)
  refine ⟨fun t _ => hu t, ?_⟩
  intro ε he he' hchart
  ext y
  unfold projectedTube
  rw [stereo_image (fun x => ∃ t ∈ Set.Icc (0 : ℝ) 1, sphereDist (edge a b t) x ≤ ε) y]
  constructor
  · rintro ⟨t, ht, hh⟩
    exact ⟨t, ht, (ball_iff (edge a b t) y _ (hu t) (hchart t ht)).1
      ((distance_iff _ _ (hu t) (inverse_unit y) ε he he').1 hh)⟩
  · rintro ⟨t, ht, hh⟩
    exact ⟨t, ht, (distance_iff _ _ (hu t) (inverse_unit y) ε he he').2
      ((ball_iff (edge a b t) y _ (hu t) (hchart t ht)).2 hh)⟩

end OMA.S_mo_455514

theorem OMA.solution : type_of% @OMA.S_mo_455514.main := OMA.S_mo_455514.solve
