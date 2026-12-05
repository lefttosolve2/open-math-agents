import OMAReductions.R_oeis_a260928_R1

private def noDivUpTo (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f + 1 =>
    if d < p then
      if p % d = 0 then false else noDivUpTo p (d + 1) f
    else true

private lemma noDivUpTo_of_prime (p d f : ℕ) (hp : p.Prime) (hd : 2 ≤ d) :
    noDivUpTo p d f = true := by
  induction f generalizing d with
  | zero => rfl
  | succ f ih =>
    unfold noDivUpTo
    split_ifs with hlt hmod
    · have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega
    · exact ih (d + 1) (by omega)
    · rfl

private def witnesses : List (ℕ × ℕ × ℕ × ℕ) :=
  [(83, 4, 21, 5), (89, 12, 52, 8), (97, 11, 53, 8), (101, 7, 29, 6), (103, 18, 63, 9), (107, 19, 62, 9), (109, 8, 41, 7), (113, 6, 19, 5),
   (127, 4, 32, 6), (131, 45, 99, 12), (137, 3, 46, 7), (139, 11, 38, 7), (149, 8, 56, 8), (151, 58, 138, 14), (157, 2, 79, 9), (163, 11, 89, 10),
   (167, 43, 101, 12), (173, 37, 159, 14), (179, 4, 45, 7), (181, 17, 32, 7), (191, 28, 116, 12), (193, 5, 116, 11), (197, 27, 73, 10), (199, 7, 57, 8),
   (211, 3, 141, 12), (223, 8, 28, 6), (227, 10, 159, 13), (229, 69, 156, 15), (233, 3, 78, 9), (239, 4, 60, 8), (241, 14, 155, 13), (251, 38, 218, 16),
   (257, 6, 43, 7), (263, 30, 114, 12), (269, 12, 157, 13), (271, 48, 96, 12), (277, 49, 147, 14), (281, 27, 229, 16), (283, 2, 142, 12), (293, 7, 42, 7),
   (307, 4, 77, 9), (311, 22, 99, 11), (313, 24, 300, 18), (317, 31, 225, 16), (331, 13, 51, 8), (337, 60, 264, 18), (347, 5, 139, 12), (349, 16, 240, 16),
   (353, 3, 118, 11), (359, 9, 40, 7), (367, 15, 49, 8), (373, 23, 146, 13), (379, 3, 253, 16), (383, 4, 96, 10), (389, 10, 39, 7), (397, 16, 273, 17),
   (401, 14, 86, 10), (409, 9, 91, 10), (419, 91, 198, 17), (421, 53, 143, 14), (431, 87, 109, 14), (433, 39, 322, 19), (439, 62, 262, 18), (443, 12, 37, 7),
   (449, 6, 75, 9), (457, 30, 259, 17), (461, 49, 207, 16), (463, 26, 374, 20), (467, 4, 117, 11), (479, 7, 137, 12), (487, 25, 39, 8), (491, 26, 170, 14),
   (499, 14, 107, 11), (503, 13, 387, 20), (509, 15, 34, 7), (521, 35, 134, 13), (523, 16, 425, 21), (541, 18, 511, 23), (547, 42, 534, 24), (557, 10, 390, 20),
   (563, 6, 94, 10), (569, 19, 30, 7), (571, 70, 155, 15), (577, 135, 265, 20), (587, 15, 274, 17), (593, 5, 356, 19), (599, 24, 25, 7), (601, 15, 561, 24),
   (607, 9, 135, 12), (613, 53, 347, 20), (617, 61, 263, 18), (619, 63, 226, 17), (631, 19, 465, 22), (641, 26, 74, 10), (643, 2, 322, 18), (647, 9, 72, 9),
   (653, 110, 374, 22), (659, 4, 165, 13), (661, 7, 189, 14), (673, 20, 101, 11), (677, 10, 474, 22), (683, 53, 116, 13), (691, 38, 491, 23), (701, 48, 628, 26),
   (709, 10, 71, 9), (719, 81, 648, 27), (727, 31, 258, 17), (733, 29, 455, 22), (739, 26, 199, 15), (743, 44, 152, 14), (751, 23, 98, 11), (757, 55, 234, 17),
   (761, 114, 247, 19), (769, 11, 70, 9), (773, 70, 254, 18), (787, 56, 520, 24), (797, 5, 319, 18), (809, 12, 472, 22), (811, 18, 766, 28), (821, 44, 56, 10),
   (823, 26, 95, 11), (827, 6, 138, 12), (829, 21, 79, 10), (839, 22, 267, 17), (853, 109, 180, 17), (857, 3, 286, 17), (859, 3, 573, 24), (863, 43, 281, 18),
   (877, 2, 439, 21), (881, 104, 737, 29), (883, 4, 221, 15), (887, 50, 479, 23), (907, 93, 868, 31), (911, 18, 658, 26), (919, 29, 412, 21), (929, 23, 202, 15),
   (937, 14, 67, 9), (941, 8, 353, 19), (947, 62, 779, 29), (953, 15, 826, 29), (967, 15, 129, 12), (971, 61, 780, 29), (977, 6, 163, 13), (983, 187, 389, 24),
   (991, 81, 208, 17), (997, 41, 535, 24)]

private def checkP (p : ℕ) : Bool :=
  if 80 < p ∧ noDivUpTo p 2 32 = true then
    witnesses.any fun t =>
      decide (t.1 = p) && decide (0 < t.2.1) && decide (2 * t.2.1 < p) &&
        decide (t.2.2.1 < p) && decide ((t.2.1 * t.2.2.1) % p = 1) &&
        decide (t.2.1 + t.2.2.1 = t.2.2.2 * t.2.2.2)
  else true

private lemma all_ok : (List.range 1001).all checkP = true := by decide +kernel

private lemma zmod_inv_val_eq {p k inv : ℕ} (hp : p.Prime)
    (hinv : inv < p) (hmul : (k * inv) % p = 1) :
    ((k : ZMod p)⁻¹).val = inv := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h1 : (k : ZMod p) * (inv : ZMod p) = 1 := by
    rw [← Nat.cast_mul, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', hmul, Nat.mod_eq_of_lt hp.one_lt]
  have hk0 : (k : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  have hinv_eq : (k : ZMod p)⁻¹ = (inv : ZMod p) :=
    mul_left_cancel₀ hk0 (by rw [mul_inv_cancel₀ hk0, h1])
  rw [hinv_eq, ZMod.val_natCast_of_lt hinv]

theorem OMA.solution : OMA.R_oeis_a260928_R1.H1 := by
  intro p hp hp80 hp1000
  have hmem : p ∈ List.range 1001 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp all_ok p hmem
  unfold checkP at h
  have hnd : noDivUpTo p 2 32 = true := noDivUpTo_of_prime p 2 32 hp (by decide)
  rw [if_pos ⟨hp80, hnd⟩] at h
  rw [List.any_eq_true] at h
  obtain ⟨⟨p', k, inv, r⟩, _, hcond⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨⟨⟨⟨⟨rfl, hk0⟩, hk2⟩, hinv⟩, hmul⟩, hsq⟩ := hcond
  refine ⟨k, hk0, hk2, ?_⟩
  rw [zmod_inv_val_eq hp hinv hmul, hsq]
  exact ⟨r, rfl⟩
