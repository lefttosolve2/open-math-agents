import OMAStatements.S_mo_392907

theorem OMA.solution : type_of% @OMA.S_mo_392907.main := by
  intro f K hlip x h hh
  have h1 : |f (x - h) - f x| ≤ K * |h| := by
    simpa only [show x - h - x = -h by ring, abs_neg] using hlip (x - h) x
  have h2 : |f (x + h) - f x| ≤ K * |h| := by
    simpa only [show x + h - x = h by ring] using hlip (x + h) x
  apply (div_le_iff₀ (abs_pos.mpr hh)).2
  calc
    |f (x - h) + f (x + h) - 2 * f x| =
        |(f (x - h) - f x) + (f (x + h) - f x)| := by congr 1; ring
    _ ≤ |f (x - h) - f x| + |f (x + h) - f x| := abs_add_le _ _
    _ ≤ K * |h| + K * |h| := add_le_add h1 h2
    _ = 2 * K * |h| := by ring