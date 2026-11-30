import OMAStatements.S_mo_16477

open Bundle
open scoped Manifold ContDiff Topology

theorem OMA.solution : type_of% @OMA.S_mo_16477.main := by
  intro E _ _ _ H _ I M _ _ _ _ _ cov hmetric htorsion ι e x hd hc i j k C
  let D := fun a b c : ι => inner ℝ (cov (fun y => e y b) x (e x a)) (e x c)
  change D i j k = _
  have skew (a b c : ι) : D a b c + D a c b = 0 := by
    have h := hmetric.mvfderiv_inner_eq (fun y => e y a) (hd b) (hd c)
    change (mfderiv% (fun y => inner ℝ (e y b) (e y c)) x) (e x a) = _ at h
    rw [(hc b c).mfderiv_eq, mfderiv_const, zero_apply] at h
    change 0 = D a b c + inner ℝ (e x b) (cov (fun y => e y c) x (e x a)) at h
    rw [real_inner_comm (cov (fun y => e y c) x (e x a)) (e x b)] at h
    exact h.symm
  have torsion (a b c : ι) : D a b c - D b a c = C a b c := by
    have h := (cov.torsion_eq_zero_iff.mp htorsion) (hd a) (hd b)
    exact (inner_sub_left (𝕜 := ℝ) _ _ _).symm.trans (congrArg (fun v => inner ℝ v (e x c)) h)
  linarith [skew i j k, skew j k i, skew k i j, torsion i j k, torsion i k j, torsion j k i]
