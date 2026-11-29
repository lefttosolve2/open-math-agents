import OMAStatements.S_mo_335264

open OMA.S_mo_335264

theorem OMA.solution : type_of% @OMA.S_mo_335264.main := by
  intro h t x y lo hi _ _ _ hx hy _ _ hlo hhi htwo hone htotal
  have three (f : Point → ℝ) (a b : Point) (v : List Point)
      (ha : ∀ z ∈ v, f a < f z) (hb : ∀ z ∈ v, f b < f z)
      (hm : 0 < minima f (cut a b v)) : 3 ≤ v.length := by
    cases v with
    | nil => simp [cut, minima] at hm
    | cons p ps =>
      have hp := ha p (by simp)
      cases ps with
      | nil => simp [cut, minima, not_lt_of_gt hp] at hm
      | cons q qs =>
        cases qs with
        | nil =>
          have hq := hb q (by simp)
          simp [cut, minima, not_lt_of_gt hp, not_lt_of_gt hq] at hm
        | cons r rs => simp
  have l := three (fun z => -h z) x y lo
    (by intro z hz; simpa [hx] using hlo z hz)
    (by intro z hz; simpa [hy] using hlo z hz) (by omega)
  have r := three h y x hi (by simpa [hy] using hhi) (by simpa [hx] using hhi) (by omega)
  rintro piece (rfl | rfl) _ <;>
    simp only [cut, List.length_cons, List.length_append, List.length_singleton, List.length_nil] <;>
    omega
