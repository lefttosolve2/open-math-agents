import FormalConjectures.ErdosProblems.«91»

section
open Finset EuclideanGeometry Real

private lemma qb {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ i j, i ≠ j → let d := (x i - x j) ^ 2 + (y i - y j) ^ 2; d = a ∨ d = b) : Fintype.card ι ≤ 6 := by
  classical
  let v (i : ι) : Fin 6 → ℝ := ![1, x i, y i, x i ^ 2, x i * y i, y i ^ 2]
  by_contra! hcard
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 fun hl : LinearIndependent ℝ v => by
    have := hl.fintype_card_le_finrank; simp at this; omega
  let L : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i, c i • LinearMap.proj i
  let T := L.comp (L.compLeft ι); let pr (f g : ι → ℝ) (i j : ι) := f i * g j
  have hL (k : Fin 6) : L (fun i => v i k) = 0 := by simpa [L, Finset.sum_apply] using congrFun hc k
  have hP (f g : ι → ℝ) : T (pr f g) = L f * L g := by
    change L (fun i => L (f i • g)) = _; simp_rw [map_smul, smul_eq_mul]
    simpa only [Pi.smul_def, smul_eq_mul, mul_comm] using L.map_smul (L g) f
  let K (i j : ι) := (((x i - x j) ^ 2 + (y i - y j) ^ 2) - a) * (((x i - x j) ^ 2 + (y i - y j) ^ 2) - b)
  let q : ι → ℝ := (fun i => x i ^ 2) + (fun i => y i ^ 2); let one : ι → ℝ := fun _ => 1
  simp [v, Fin.forall_fin_succ] at hL
  have he : K = pr (fun i => q i ^ 2 - (a + b) * q i + a * b) one + pr one (fun i => q i ^ 2 - (a + b) * q i) +
      pr (fun i => 2 * q i) q + pr (fun i => (a + b - 4 * q i) * x i) x + pr x (fun i => (a + b - 4 * q i) * x i) +
      pr (fun i => (a + b - 4 * q i) * y i) y + pr y (fun i => (a + b - 4 * q i) * y i) +
      pr (fun i => 4 * x i ^ 2) (fun i => x i ^ 2) + pr (fun i => 8 * x i * y i) (fun i => x i * y i) +
      pr (fun i => 4 * y i ^ 2) (fun i => y i ^ 2) := by funext i j; simp only [K, pr, q, one, Pi.add_apply]; ring
  have h0 : T K = 0 := by rw [he]; simp only [map_add, hP, q, one, hL, zero_mul, mul_zero, add_zero]
  have hd (i j : ι) : K i j = if i = j then a * b else 0 := by
    split_ifs with hij
    · subst j; simp [K]
    · rcases h i j hij with hh | hh <;> simp [K, hh]
  have hp : 0 < T K := by
    rw [show T K = ∑ i, c i ^ 2 * (a * b) by simp [T, L, hd, mul_ite, sq, mul_assoc]]
    exact sum_pos' (fun i _ => by positivity) ⟨i₀, mem_univ _, by positivity⟩
  linarith

private lemma sl (A : Finset ℝ²) (hc : #A = 7) : 3 ≤ distinctDistances A := by
  classical
  by_contra! hsm
  have hp t (ht : t ∈ distanceSet A) : 0 < t := by obtain ⟨⟨p, q⟩, h, rfl⟩ := mem_image.1 ht; exact dist_pos.2 (mem_offDiag.1 h).2.2
  have ⟨r, hr, u, hu, h⟩ : ∃ r > 0, ∃ u > 0, ∀ t ∈ distanceSet A, t = r ∨ t = u := by
    have hsc : #(distanceSet A) ≤ 2 := by change distinctDistances A ≤ 2; omega
    generalize distanceSet A = s at hsc hp ⊢
    rcases Nat.eq_zero_or_pos #s with hz | hz
    · exact ⟨1, one_pos, 1, one_pos, by simp [card_eq_zero.1 hz]⟩
    by_cases ho : #s = 1
    · obtain ⟨r, rfl⟩ := card_eq_one.1 ho; exact ⟨r, hp r (by simp), r, hp r (by simp), by simp⟩
    obtain ⟨r, u, _, rfl⟩ := card_eq_two.1 (show #s = 2 by omega); exact ⟨r, hp r (by simp), u, hp u (by simp), by simp⟩
  have hsize := qb (ι := A) (fun p => p.1 0) (fun p => p.1 1) (r ^ 2) (u ^ 2) (sq_pos_of_pos hr) (sq_pos_of_pos hu) fun i j hij => by
    have hd : dist i.1 j.1 ∈ distanceSet A := mem_image.2 ⟨(i.1, j.1), mem_offDiag.2 ⟨i.2, j.2, fun e => hij (Subtype.ext e)⟩, rfl⟩
    have hsq : dist i.1 j.1 ^ 2 = (i.1 0 - j.1 0) ^ 2 + (i.1 1 - j.1 1) ^ 2 := by rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [dist_eq, sq_abs]
    rcases h _ hd with e | e <;> rw [e] at hsq
    · exact .inl hsq.symm
    · exact .inr hsq.symm
  simpa [hc] using hsize

private noncomputable def R : ℝ := 1 / (2 * sin (π / 7))
private noncomputable def ang (k : ℕ) : ℝ := 2 * π * k / 7
private noncomputable def vt (k : ℕ) : ℝ² := !₂[R * cos (ang k) + R * cos (π / 7), R * sin (ang k) + R * sin (4 * π / 7)]
private noncomputable def ch (k : ℕ) : ℝ := 2 * R * sin (π * k / 7)

private lemma cp {k : ℕ} (hk : 0 < k) (hk' : k < 7) : 0 < ch k := by
  have hr : 0 < sin (π / 7) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hl : (k : ℝ) < 7 := by exact_mod_cast hk'
  have hs := sin_pos_of_pos_of_lt_pi (x := π * k / 7) (by positivity) (by nlinarith [mul_lt_mul_of_pos_left hl pi_pos])
  dsimp [ch, R]; positivity

private lemma vd {i j : ℕ} (hij : i < j) (hj : j < 7) : dist (vt i) (vt j) = ch (j - i) := by
  apply (sq_eq_sq₀ dist_nonneg (cp (by omega : 0 < j - i) (by omega)).le).1
  let t := π * (↑(j - i) : ℝ) / 7
  have hab : ang j - ang i = 2 * t := by dsimp [ang, t]; rw [Nat.cast_sub hij.le]; ring
  have hcos := cos_sub (ang j) (ang i); rw [hab, cos_two_mul_eq_one_sub] at hcos
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [vt, dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, ch]
  change (_ + _) = (2 * R * sin t) ^ 2
  linear_combination (norm := ring_nf) R ^ 2 * sin_sq_add_cos_sq (ang i) + R ^ 2 * sin_sq_add_cos_sq (ang j) + 2 * R ^ 2 * hcos

private lemma cm {k : ℕ} (hk : 0 < k) (hk' : k < 7) : ch k ∈ ({ch 1, ch 2, ch 3} : Finset ℝ) := by
  classical
  have hs (n m : ℕ) (hnm : n + m = 7) : ch n = ch m := by
    have hm : (n : ℝ) + m = 7 := by exact_mod_cast hnm
    simp only [ch, show π * n / 7 = π - π * m / 7 by linear_combination π / 7 * hm, sin_pi_sub]
  interval_cases k <;> simp [hs 4 3 (by decide), hs 5 2 (by decide), hs 6 1 (by decide)]

theorem OMA.solution : type_of% @Erdos91.erdos_91.test.circleSeven_optimal := by
  classical
  have cc : #Erdos91.circleSeven = 7 := by
    change #((range 7).image vt) = 7; rw [card_image_of_injOn, card_range]
    intro i hi j hj he; by_contra hn
    wlog h : i < j generalizing i j
    · exact this hj hi he.symm (Ne.symm hn) (by omega)
    have hpos := cp (k := j - i) (by omega) (by have := mem_range.1 hj; omega)
    rw [← vd h (mem_range.1 hj), he, dist_self] at hpos; exact lt_irrefl _ hpos
  have cu : distinctDistances Erdos91.circleSeven ≤ 3 := (card_le_card (show distanceSet Erdos91.circleSeven ⊆ {ch 1, ch 2, ch 3} from fun t ht => by
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 ht; obtain ⟨hp, hq, hne⟩ := mem_offDiag.1 hpq
    change p ∈ (range 7).image vt at hp; change q ∈ (range 7).image vt at hq
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hp; obtain ⟨j, hj, rfl⟩ := mem_image.1 hq
    have h₁ := mem_range.1 hi; have h₂ := mem_range.1 hj; change dist (vt i) (vt j) ∈ _
    rcases lt_trichotomy i j with h | h | h
    · rw [vd h h₂]; exact cm (by omega) (by omega)
    · exact False.elim (hne (congrArg vt h))
    · rw [dist_comm, vd h h₁]; exact cm (by omega) (by omega))).trans card_le_three
  exact ⟨cc, le_antisymm (cu.trans (le_csInf ⟨_, Erdos91.circleSeven, cc, rfl⟩ (by rintro _ ⟨A, hA, rfl⟩; exact sl A hA))) (Nat.sInf_le ⟨_, cc, rfl⟩)⟩

end
