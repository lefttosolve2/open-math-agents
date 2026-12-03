import OMAStatements.S_arxiv_1807_09640
import Mathlib

/-!
The left inverse property is a direct computation. For the equality of images: a point
restrictedQuotient z is baseChange of (s, -(z1^2 - z2^2)^2/4 + s^2/8) with s = z1^2 + z2^2;
conversely, for (a, b) we take square roots w of a^2/2 - 4b, then z1, z2 with
z1^2 = (a + w)/2 and z2^2 = (a - w)/2 (the complex numbers are algebraically closed).
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_09640.main := by
  refine ⟨fun t => ?_, ?_⟩
  · refine Prod.ext rfl ?_
    show t.2 - t.1 ^ 2 / 8 + t.1 ^ 2 / 8 = t.2
    ring
  · ext p
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_eq_mul_self (a ^ 2 / 2 - 4 * b)
      obtain ⟨z1, h1⟩ := IsAlgClosed.exists_eq_mul_self ((a + w) / 2)
      obtain ⟨z2, h2⟩ := IsAlgClosed.exists_eq_mul_self ((a - w) / 2)
      have hs : z1 ^ 2 + z2 ^ 2 = a := by linear_combination -h1 - h2
      have hP : z1 ^ 2 * z2 ^ 2 = a ^ 2 / 8 + b := by
        linear_combination (-z2 ^ 2) * h1 + (-(a + w) / 2) * h2 + hw / 4
      refine ⟨(z1, z2), ?_⟩
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
      · show z1 ^ 2 + z2 ^ 2 = a
        exact hs
      · show -(z1 ^ 2 - z2 ^ 2) ^ 2 / 4 = b - a ^ 2 / 8
        linear_combination (h1 - h2) * (z1 ^ 2 - z2 ^ 2 + w) / 4 + hw / 4
      · show -(z1 ^ 2 + z2 ^ 2) * z1 ^ 2 * z2 ^ 2 / 6 + 7 * (z1 ^ 2 + z2 ^ 2) ^ 3 / 216
          = 5 * a ^ 3 / 432 - a * b / 6
        linear_combination (7 * ((z1 ^ 2 + z2 ^ 2) ^ 2 + (z1 ^ 2 + z2 ^ 2) * a + a ^ 2) / 216
          - (a ^ 2 / 8 + b) / 6) * hs + (-(z1 ^ 2 + z2 ^ 2) / 6) * hP
    · rintro ⟨⟨x, y⟩, rfl⟩
      refine ⟨(x ^ 2 + y ^ 2, -(x ^ 2 - y ^ 2) ^ 2 / 4 + (x ^ 2 + y ^ 2) ^ 2 / 8), ?_⟩
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
      · show -(x ^ 2 - y ^ 2) ^ 2 / 4 + (x ^ 2 + y ^ 2) ^ 2 / 8 - (x ^ 2 + y ^ 2) ^ 2 / 8
          = -(x ^ 2 - y ^ 2) ^ 2 / 4
        ring
      · show 5 * (x ^ 2 + y ^ 2) ^ 3 / 432
            - (x ^ 2 + y ^ 2) * (-(x ^ 2 - y ^ 2) ^ 2 / 4 + (x ^ 2 + y ^ 2) ^ 2 / 8) / 6
          = -(x ^ 2 + y ^ 2) * x ^ 2 * y ^ 2 / 6 + 7 * (x ^ 2 + y ^ 2) ^ 3 / 216
        ring
