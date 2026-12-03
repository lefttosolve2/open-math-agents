import OMAReductions.R_oeis_a268597_R1

-- Witnesses in increasing order of the required remainder.
private def witnesses : List ℕ :=
  [1, 4, 9, 8, 25, 18, 15, 16, 21, 50, 35, 36, 33, 98, 39, 32, 65, 54, 51, 100, 45, 70, 95,
   72, 69, 338, 63, 196, 161, 110, 87, 64, 93, 130, 75, 108, 217, 182, 99, 200, 185, 170, 123,
   140, 117, 190, 215, 144, 141, 250, 235, 676, 329, 162, 159, 392, 153, 322, 371, 220, 177,
   494, 135, 128, 305, 290, 427, 260, 201, 310, 335, 216, 213, 434, 207, 364, 245, 638, 511,
   400, 189, 370, 395, 340, 249, 518, 415, 280, 581, 410, 267, 380, 261, 430, 623, 288, 1501,
   602, 279, 500, 485, 462, 303, 1352, 225, 658, 515, 324, 321, 350, 231, 784, 545, 530, 339,
   644, 297, 742, 539, 440, 1331, 1634, 1243, 988, 625, 510, 255, 256, 273, 610, 635, 580,
   393, 854, 351, 520, 917, 570, 411, 620, 285, 670, 363, 432, 385, 938, 423, 868, 1529, 550,
   447, 728, 453, 490, 755, 1276, 1057, 1022, 471, 800, 785, 486, 1099, 740, 357, 790, 455,
   680, 345, 650, 459, 1036, 1169, 830, 375, 560, 865, 1162, 1211, 820, 537, 2054, 399, 760,
   905, 890, 847, 860, 405, 1246, 1991, 576, 573, 3002, 507, 1204, 965, 870, 591, 1000, 597]

-- Compute the totient from the distinct prime factors of each witness.
private def phiProduct (x : ℕ) : ℕ :=
  (x / ∏ p ∈ x.primeFactors, p) * ∏ p ∈ x.primeFactors, (p - 1)

private def validEntry (e : ℕ × ℕ) : Prop :=
  0 < e.1 ∧ (e.1 - 1) % phiProduct e.1 = e.2

private theorem validTable : ∀ e ∈ witnesses.zipIdx, validEntry e := by
  unfold validEntry
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a268597_R1.H1 := by
  intro n hn
  have hlen : witnesses.length = 201 := by decide +kernel
  have hi : n < witnesses.length := by omega
  have h := (List.forall_mem_zipIdx' (p := validEntry)).mp validTable n hi
  refine ⟨witnesses[n], h.1, ?_⟩
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact h.2
