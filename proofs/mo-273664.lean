import OMAStatements.S_mo_273664

open OMA.S_mo_273664

theorem OMA.solution : type_of% @OMA.S_mo_273664.main := by
  intro a h b e f c d A B X _
  have meet_iff (J G : Pt) (hd : det (sub J A) (sub G B) ≠ 0) :
      (det (sub X A) (sub J A) = 0 ∧ det (sub X B) (sub G B) = 0) ↔
        X = meet A B J G := by
    let u := sub J A
    let w := sub G B
    let D := det u w
    let t := det (sub B A) w / D
    let P : Pt := (A.1 + t * u.1, A.2 + t * u.2)
    have hD : D ≠ 0 := hd
    have ht : t * D = det (sub B A) w := div_mul_cancel₀ _ hD
    have hpA : det (sub P A) u = 0 := by
      simp only [P, sub, det]
      ring
    have hpB : det (sub P B) w = 0 := by
      calc
        det (sub P B) w = t * D - det (sub B A) w := by
          simp only [P, D, sub, det]
          ring
        _ = 0 := by rw [ht, sub_self]
    change (det (sub X A) u = 0 ∧ det (sub X B) w = 0) ↔ X = P
    constructor
    · rintro ⟨hxA, hxB⟩
      have hu : det (sub X P) u = 0 := by
        calc
          det (sub X P) u = det (sub X A) u - det (sub P A) u := by
            simp only [sub, det]
            ring
          _ = 0 := by rw [hxA, hpA, sub_self]
      have hw : det (sub X P) w = 0 := by
        calc
          det (sub X P) w = det (sub X B) w - det (sub P B) w := by
            simp only [sub, det]
            ring
          _ = 0 := by rw [hxB, hpB, sub_self]
      have h₁ : (X.1 - P.1) * D = 0 := by
        calc
          (X.1 - P.1) * D = det (sub X P) w * u.1 - det (sub X P) u * w.1 := by
            simp only [D, sub, det]
            ring
          _ = 0 := by simp [hu, hw]
      have h₂ : (X.2 - P.2) * D = 0 := by
        calc
          (X.2 - P.2) * D = det (sub X P) w * u.2 - det (sub X P) u * w.2 := by
            simp only [D, sub, det]
            ring
          _ = 0 := by simp [hu, hw]
      exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right hD))
        (sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right hD))
    · intro hx
      simpa only [hx] using And.intro hpA hpB
  let Q (m v : Pt) := F a h b e f c m + a * v.1^2 + 2*h*v.1*v.2 + b*v.2^2
  let L (m v : Pt) := (2*a*m.1 + 2*h*m.2 + e)*v.1 + (2*h*m.1 + 2*b*m.2 + f)*v.2
  have expand (m v : Pt) :
      F a h b e f c (m.1+v.1,m.2+v.2) = Q m v + L m v ∧
        F a h b e f c (m.1-v.1,m.2-v.2) = Q m v - L m v := by
    constructor <;> simp only [F, Q, L] <;> ring
  constructor
  · rintro ⟨J, G, hJ, hG, hdist, hd, hxA, hxB⟩
    let m : Pt := ((J.1 + G.1)/2, (J.2 + G.2)/2)
    let v : Pt := ((J.1 - G.1)/2, (J.2 - G.2)/2)
    have hmJ : (m.1+v.1,m.2+v.2) = J := by
      apply Prod.ext <;> dsimp [m, v] <;> ring
    have hmG : (m.1-v.1,m.2-v.2) = G := by
      apply Prod.ext <;> dsimp [m, v] <;> ring
    obtain ⟨hp, hn⟩ := expand m v
    rw [hmJ, hJ] at hp
    rw [hmG, hG] at hn
    have hl : L m v = 0 := by linarith only [hp, hn]
    have hq : Q m v = 0 := by linarith only [hp, hn]
    refine ⟨m, v, ?_, hl, hq, ?_, ?_⟩
    · dsimp [v]
      nlinarith only [hdist]
    · simpa only [hmJ, hmG] using hd
    · simpa only [hmJ, hmG] using (meet_iff J G hd).mp ⟨hxA, hxB⟩
  · rintro ⟨m, v, hv, hl, hq, hd, hx⟩
    let J : Pt := (m.1+v.1,m.2+v.2)
    let G : Pt := (m.1-v.1,m.2-v.2)
    obtain ⟨hp, hn⟩ := expand m v
    have hl' : L m v = 0 := hl
    have hq' : Q m v = 0 := hq
    rw [hl', hq', add_zero] at hp
    rw [hl', hq', sub_zero] at hn
    obtain ⟨hxA, hxB⟩ := (meet_iff J G hd).mpr hx
    refine ⟨J, G, hp, hn, ?_, hd, hxA, hxB⟩
    dsimp [J, G]
    nlinarith only [hv]
