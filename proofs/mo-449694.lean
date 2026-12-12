import OMAStatements.S_mo_449694

namespace OMA.P_mo_449694

open OMA.S_mo_449694

section GeneralCanonicalPath

private lemma path_telescope {S : Type} (f : S → ℝ) :
    ∀ {x y : S} (γ : List (S × S)), IsPath x y γ →
      f x - f y = (γ.map (fun e => f e.1 - f e.2)).sum
  | x, y, [], h => by
      dsimp [IsPath] at h
      subst h
      simp
  | x, y, (u, v) :: rest, h => by
      rcases h with ⟨rfl, hrest⟩
      simp only [List.map_cons, List.sum_cons]
      rw [← path_telescope f rest hrest]
      ring

private lemma list_sum_nonneg {α : Type*} {l : List α} {g : α → ℝ}
    (hg : ∀ x ∈ l, 0 ≤ g x) : 0 ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (hg a (List.mem_cons_self ..))
        (ih (fun x hx => hg x (List.mem_cons_of_mem a hx)))

private lemma list_weighted_cauchy_schwarz {α : Type*} (a b : α → ℝ) :
    ∀ (l : List α), (∀ e ∈ l, 0 < b e) →
      (l.map a).sum ^ 2 ≤ (l.map b).sum * (l.map (fun e => a e ^ 2 / b e)).sum
  | [], _ => by simp
  | e :: rest, hb => by
      have hbe : 0 < b e := hb e (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, 0 < b x := fun x hx => hb x (List.mem_cons_of_mem e hx)
      have ih := list_weighted_cauchy_schwarz a b rest hrest
      simp only [List.map_cons, List.sum_cons]
      set A := (rest.map a).sum
      set B := (rest.map b).sum
      set D := (rest.map (fun x => a x ^ 2 / b x)).sum
      have hB : 0 ≤ B := list_sum_nonneg (fun x hx => le_of_lt (hrest x hx))
      have hD : 0 ≤ D := list_sum_nonneg (fun x hx =>
        div_nonneg (sq_nonneg (a x)) (le_of_lt (hrest x hx)))
      have hu : 0 ≤ b e * D := mul_nonneg (le_of_lt hbe) hD
      have hv : 0 ≤ B * (a e ^ 2 / b e) :=
        mul_nonneg hB (div_nonneg (sq_nonneg (a e)) (le_of_lt hbe))
      have huv_sq : (2 * a e * A) ^ 2 ≤ (b e * D + B * (a e ^ 2 / b e)) ^ 2 := by
        have hprod : b e * D * (B * (a e ^ 2 / b e)) = B * D * a e ^ 2 := by
          field_simp [ne_of_gt hbe]
        have h1 : (2 * a e * A) ^ 2 = 4 * a e ^ 2 * A ^ 2 := by ring
        have h2 : (b e * D + B * (a e ^ 2 / b e)) ^ 2 =
            (b e * D - B * (a e ^ 2 / b e)) ^ 2 + 4 * (b e * D * (B * (a e ^ 2 / b e))) := by
          ring
        rw [h1, h2, hprod]
        have h3 : 4 * a e ^ 2 * A ^ 2 ≤ 4 * (B * D * a e ^ 2) := by
          have := mul_le_mul_of_nonneg_left ih
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg (a e)))
          linarith
        linarith [sq_nonneg (b e * D - B * (a e ^ 2 / b e))]
      have hcross : 2 * a e * A ≤ b e * D + B * (a e ^ 2 / b e) := by
        nlinarith [add_nonneg hu hv]
      have hmul : b e * (a e ^ 2 / b e) = a e ^ 2 := mul_div_cancel₀ _ (ne_of_gt hbe)
      have hexp : (b e + B) * (a e ^ 2 / b e + D) =
          a e ^ 2 + b e * D + B * (a e ^ 2 / b e) + B * D := by
        calc (b e + B) * (a e ^ 2 / b e + D)
            = b e * (a e ^ 2 / b e) + b e * D + B * (a e ^ 2 / b e) + B * D := by ring
          _ = a e ^ 2 + b e * D + B * (a e ^ 2 / b e) + B * D := by rw [hmul]
      rw [hexp]
      nlinarith

private lemma ofReal_list_sum {α : Type*} (g : α → ℝ) :
    ∀ (l : List α), (∀ x ∈ l, 0 ≤ g x) →
      ENNReal.ofReal (l.map g).sum = (l.map (fun x => ENNReal.ofReal (g x))).sum
  | [], _ => by simp
  | a :: rest, hg => by
      simp only [List.map_cons, List.sum_cons]
      have ha : 0 ≤ g a := hg a (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, 0 ≤ g x := fun x hx => hg x (List.mem_cons_of_mem a hx)
      rw [ENNReal.ofReal_add ha (list_sum_nonneg hrest), ofReal_list_sum g rest hrest]

private lemma list_sum_eq_tsum_ite {α : Type*} (g : α → ENNReal) :
    ∀ (l : List α), l.Nodup →
      (l.map g).sum = (open Classical in ∑' e : α, if e ∈ l then g e else 0)
  | [], _ => by simp
  | a :: rest, hnd => by
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨ha_not, hnd_rest⟩
      simp only [List.map_cons, List.sum_cons]
      rw [list_sum_eq_tsum_ite g rest hnd_rest]
      classical
      have hsplit : ∀ e : α, (if e ∈ a :: rest then g e else 0) =
          (if e = a then g e else 0) + (if e ∈ rest then g e else 0) := by
        intro e
        by_cases hea : e = a
        · subst hea
          simp [ha_not]
        · simp [hea]
      simp_rw [hsplit]
      rw [ENNReal.tsum_add, tsum_ite_eq]

private lemma path_cauchy_schwarz_ennreal {S : Type} (w : S × S → ENNReal)
    (hw : ∀ e, 0 < w e ∧ w e ≠ ⊤) (f : S → ℝ) {x y : S} (γ : List (S × S))
    (hpath : IsPath x y γ) (hnd : γ.Nodup) :
    ENNReal.ofReal ((f x - f y) ^ 2) ≤
      pathWeight w γ *
        (open Classical in
          ∑' e : S × S, if e ∈ γ then ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e else 0) := by
  have hb_pos : ∀ e ∈ γ, 0 < (w e).toReal := fun e _ =>
    ENNReal.toReal_pos (ne_of_gt (hw e).1) (hw e).2
  have hcs := list_weighted_cauchy_schwarz (fun e : S × S => f e.1 - f e.2)
    (fun e => (w e).toReal) γ hb_pos
  rw [← path_telescope f γ hpath] at hcs
  have h1 : ENNReal.ofReal ((f x - f y) ^ 2) ≤
      ENNReal.ofReal ((γ.map (fun e => (w e).toReal)).sum *
        (γ.map (fun e => (f e.1 - f e.2) ^ 2 / (w e).toReal)).sum) :=
    ENNReal.ofReal_le_ofReal hcs
  have hb_nn : ∀ e ∈ γ, 0 ≤ (w e).toReal := fun e he => le_of_lt (hb_pos e he)
  have hd_nn : ∀ e ∈ γ, 0 ≤ (f e.1 - f e.2) ^ 2 / (w e).toReal := fun e he =>
    div_nonneg (sq_nonneg _) (le_of_lt (hb_pos e he))
  rw [ENNReal.ofReal_mul (list_sum_nonneg hb_nn),
    ofReal_list_sum (fun e => (w e).toReal) γ hb_nn,
    ofReal_list_sum (fun e => (f e.1 - f e.2) ^ 2 / (w e).toReal) γ hd_nn] at h1
  have hmap_w : γ.map (fun e => ENNReal.ofReal (w e).toReal) = γ.map w := by
    apply List.map_congr_left
    intro e _
    exact ENNReal.ofReal_toReal (hw e).2
  have hmap_d : γ.map (fun e => ENNReal.ofReal ((f e.1 - f e.2) ^ 2 / (w e).toReal)) =
      γ.map (fun e => ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e) := by
    apply List.map_congr_left
    intro e he
    rw [ENNReal.ofReal_div_of_pos (hb_pos e he), ENNReal.ofReal_toReal (hw e).2]
  rw [hmap_w, hmap_d] at h1
  rw [list_sum_eq_tsum_ite (fun e => ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e) γ hnd] at h1
  refine h1.trans_eq ?_
  unfold pathWeight
  congr 1; congr 1; ext e; split_ifs <;> rfl

private lemma countable_canonical_path_poincare
    (S : Type) (π : S → ENNReal) (c : S × S → ENNReal)
    (γ : S → S → List (S × S)) (w : S × S → ENNReal) (C : ENNReal)
    (hγ : ∀ x y, IsPath x y (γ x y) ∧ (γ x y).Nodup)
    (hw : ∀ e, 0 < w e ∧ w e ≠ ⊤)
    (hcong : ∀ e, weightedCongestion π γ w e ≤ C * w e * c e)
    (f : S → ℝ) :
    varianceSum π f ≤ C * dirichletSum c f := by
  classical
  unfold varianceSum dirichletSum
  have hstep1 :
      (∑' x : S, ∑' y : S, π x * π y * ENNReal.ofReal ((f x - f y) ^ 2)) ≤
      ∑' x : S, ∑' y : S, ∑' e : S × S,
        (if e ∈ γ x y then
          π x * π y * pathWeight w (γ x y) * (ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e)
        else 0) := by
    apply ENNReal.tsum_le_tsum
    intro x
    apply ENNReal.tsum_le_tsum
    intro y
    have hcs := path_cauchy_schwarz_ennreal w hw f (γ x y) (hγ x y).1 (hγ x y).2
    calc π x * π y * ENNReal.ofReal ((f x - f y) ^ 2)
        ≤ π x * π y * (pathWeight w (γ x y) *
            ∑' e : S × S, if e ∈ γ x y then
              ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e else 0) := by gcongr
      _ = (π x * π y * pathWeight w (γ x y)) *
            ∑' e : S × S, if e ∈ γ x y then
              ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e else 0 := by ring
      _ = ∑' e : S × S, (π x * π y * pathWeight w (γ x y)) *
            (if e ∈ γ x y then ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e else 0) := by
          rw [← ENNReal.tsum_mul_left]
      _ = ∑' e : S × S, if e ∈ γ x y then
            π x * π y * pathWeight w (γ x y) * (ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e)
          else 0 := by
          congr 1; ext e
          split_ifs <;> simp
  have hswap :
      (∑' x : S, ∑' y : S, ∑' e : S × S,
        if e ∈ γ x y then
          π x * π y * pathWeight w (γ x y) * (ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e)
        else 0) =
      ∑' e : S × S,
        weightedCongestion π γ w e * (ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e) := by
    calc (∑' x : S, ∑' y : S, ∑' e : S × S,
            if e ∈ γ x y then
              π x * π y * pathWeight w (γ x y) * (ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e)
            else 0)
        = ∑' x : S, ∑' e : S × S, ∑' y : S,
            if e ∈ γ x y then
              π x * π y * pathWeight w (γ x y) * (ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e)
            else 0 := by
          congr 1; ext x; exact ENNReal.tsum_comm
      _ = ∑' e : S × S, ∑' x : S, ∑' y : S,
            if e ∈ γ x y then
              π x * π y * pathWeight w (γ x y) * (ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e)
            else 0 := ENNReal.tsum_comm
      _ = ∑' e : S × S,
            weightedCongestion π γ w e * (ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e) := by
          congr 1; ext e
          unfold weightedCongestion
          rw [← ENNReal.tsum_mul_right]
          congr 1; ext x
          rw [← ENNReal.tsum_mul_right]
          congr 1; ext y
          split_ifs <;> simp
  have hstep2 :
      (∑' e : S × S,
        weightedCongestion π γ w e * (ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e)) ≤
      ∑' e : S × S, C * (c e * ENNReal.ofReal ((f e.1 - f e.2) ^ 2)) := by
    apply ENNReal.tsum_le_tsum
    intro e
    have hw0 : w e ≠ 0 := ne_of_gt (hw e).1
    have hwtop : w e ≠ ⊤ := (hw e).2
    calc weightedCongestion π γ w e * (ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e)
        ≤ (C * w e * c e) * (ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e) := by
          have := hcong e
          gcongr
      _ = C * c e * (w e * (ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e)) := by ring
      _ = C * c e * ENNReal.ofReal ((f e.1 - f e.2) ^ 2) := by
          rw [ENNReal.mul_div_cancel hw0 hwtop]
      _ = C * (c e * ENNReal.ofReal ((f e.1 - f e.2) ^ 2)) := by rw [mul_assoc]
  calc (∑' x : S, ∑' y : S, π x * π y * ENNReal.ofReal ((f x - f y) ^ 2))
      ≤ ∑' e : S × S, C * (c e * ENNReal.ofReal ((f e.1 - f e.2) ^ 2)) :=
        hstep1.trans (hswap.le.trans hstep2)
    _ = C * ∑' e : S × S, c e * ENNReal.ofReal ((f e.1 - f e.2) ^ 2) :=
        ENNReal.tsum_mul_left
    _ = C * ∑' u : S, ∑' v : S, c (u, v) * ENNReal.ofReal ((f u - f v) ^ 2) := by
        rw [ENNReal.tsum_prod (f := fun u v => c (u, v) * ENNReal.ofReal ((f u - f v) ^ 2))]

end GeneralCanonicalPath

section MM1Chain

private lemma ennreal_one_sub_quarter : (1 : ENNReal) - (1 / 4 : ENNReal) = (3 / 4 : ENNReal) := by
  have h1 : (1 : ENNReal) = ENNReal.ofReal 1 := by norm_num
  have h14 : (1 / 4 : ENNReal) = ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have h34 : (3 / 4 : ENNReal) = ENNReal.ofReal (3 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [h14, h34, h1, ← ENNReal.ofReal_sub _ (by norm_num)]
  norm_num

private lemma ennreal_one_sub_half : (1 : ENNReal) - (1 / 2 : ENNReal) = (1 / 2 : ENNReal) := by
  have h1 : (1 : ENNReal) = ENNReal.ofReal 1 := by norm_num
  have h12 : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [h12, h1, ← ENNReal.ofReal_sub _ (by norm_num)]
  norm_num

private lemma ennreal_quarter_mul_two : (1 / 4 : ENNReal) * 2 = (1 / 2 : ENNReal) := by
  have h14 : (1 / 4 : ENNReal) = ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have h12 : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have h2 : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
  rw [h14, h12, h2, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private lemma ennreal_three_quarter_sq_quarter :
    (3 / 4 : ENNReal) * ((3 / 4 : ENNReal) * (1 / 4 : ENNReal)) = (9 / 64 : ENNReal) := by
  have h34 : (3 / 4 : ENNReal) = ENNReal.ofReal (3 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have h14 : (1 / 4 : ENNReal) = ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have h964 : (9 / 64 : ENNReal) = ENNReal.ofReal (9 / 64) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [h34, h14, h964, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private lemma tsum_mm1Pi : (∑' n : ℕ, mm1Pi n) = 1 := by
  unfold mm1Pi
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ennreal_one_sub_quarter]
  exact ENNReal.mul_inv_cancel (by norm_num) (ENNReal.div_ne_top (by norm_num) (by norm_num))

private lemma mm1Cond_symm (u v : ℕ) : mm1Cond (u, v) = mm1Cond (v, u) := by
  unfold mm1Cond
  dsimp only
  split_ifs <;> first | rfl | omega

private lemma mem_natGeodesic_up (u x y : ℕ) :
    (u, u + 1) ∈ natGeodesic x y ↔ x ≤ u ∧ u < y := by
  unfold natGeodesic
  split_ifs with hxy
  · simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨i, hi, h1, _⟩
      omega
    · rintro ⟨hxu, huy⟩
      refine ⟨u - x, by omega, by omega, by omega⟩
  · simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨i, hi, h1, h2⟩
      omega
    · rintro ⟨hxu, huy⟩
      omega

private lemma mem_natGeodesic_down (v x y : ℕ) :
    (v + 1, v) ∈ natGeodesic x y ↔ y ≤ v ∧ v < x := by
  unfold natGeodesic
  split_ifs with hxy
  · simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨i, hi, h1, h2⟩
      omega
    · rintro ⟨hyv, hvx⟩
      omega
  · simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨i, hi, h1, _⟩
      omega
    · rintro ⟨hyv, hvx⟩
      refine ⟨x - (v + 1), by omega, by omega, by omega⟩

private lemma not_mem_natGeodesic_other {u v : ℕ} (h1 : v ≠ u + 1) (h2 : u ≠ v + 1) (x y : ℕ) :
    (u, v) ∉ natGeodesic x y := by
  unfold natGeodesic
  split_ifs with hxy
  · simp only [List.mem_map, List.mem_range, Prod.mk.injEq, not_exists, not_and]
    intro i _ hu hv
    omega
  · simp only [List.mem_map, List.mem_range, Prod.mk.injEq, not_exists, not_and]
    intro i hi hu hv
    omega

private lemma isPath_natGeodesic_up (x : ℕ) :
    ∀ m : ℕ, IsPath x (x + m) ((List.range m).map (fun i => (x + i, x + i + 1)))
  | 0 => by simp [IsPath]
  | m + 1 => by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine ⟨by simp, ?_⟩
      have h := isPath_natGeodesic_up (x + 1) m
      have h1 : x + (m + 1) = x + 1 + m := by omega
      rw [h1]
      have hmap : List.map ((fun i => (x + i, x + i + 1)) ∘ Nat.succ) (List.range m) =
          List.map (fun i => (x + 1 + i, x + 1 + i + 1)) (List.range m) := by
        apply List.map_congr_left
        intro i _
        simp only [Function.comp_apply, Prod.mk.injEq]
        exact ⟨by omega, by omega⟩
      rw [hmap]
      exact h

private lemma isPath_natGeodesic_down :
    ∀ (m y : ℕ), IsPath (y + m) y ((List.range m).map (fun i => (y + m - i, y + m - i - 1)))
  | 0, y => by simp [IsPath]
  | m + 1, y => by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine ⟨by simp, ?_⟩
      have h := isPath_natGeodesic_down m y
      have h1 : y + (m + 1) - 0 - 1 = y + m := by omega
      rw [h1]
      have hmap : List.map ((fun i => (y + (m + 1) - i, y + (m + 1) - i - 1)) ∘ Nat.succ)
          (List.range m) = List.map (fun i => (y + m - i, y + m - i - 1)) (List.range m) := by
        apply List.map_congr_left
        intro i _
        simp only [Function.comp_apply, Prod.mk.injEq]
        exact ⟨by omega, by omega⟩
      rw [hmap]
      exact h

private lemma natGeodesic_isPath_and_nodup (x y : ℕ) :
    IsPath x y (natGeodesic x y) ∧ (natGeodesic x y).Nodup := by
  unfold natGeodesic
  split_ifs with hxy
  · constructor
    · have h := isPath_natGeodesic_up x (y - x)
      rwa [Nat.add_sub_of_le hxy] at h
    · apply List.Nodup.map _ List.nodup_range
      intro i j hij
      have hfst := congrArg Prod.fst hij
      dsimp only at hfst
      omega
  · constructor
    · have h := isPath_natGeodesic_down (x - y) y
      have h1 : y + (x - y) = x := by omega
      rwa [h1] at h
    · refine List.nodup_map_iff_inj_on List.nodup_range |>.mpr ?_
      intro i hi j hj hij
      rw [List.mem_range] at hi hj
      have hfst := congrArg Prod.fst hij
      dsimp only at hfst
      omega

private lemma pathWeight_unweighted_zero_succ (k : ℕ) :
    pathWeight (fun _ : ℕ × ℕ => (1 : ENNReal)) (natGeodesic 0 (k + 1)) = (k + 1 : ℕ) := by
  unfold pathWeight natGeodesic
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, List.map_map]
  have hmap : List.map ((fun _ : ℕ × ℕ => (1 : ENNReal)) ∘ fun i => (0 + i, 0 + i + 1))
      (List.range (k + 1)) = List.replicate (k + 1) (1 : ENNReal) := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp
  rw [hmap, List.sum_replicate, nsmul_eq_mul, mul_one]

private lemma unweighted_congestion_unbounded (C : ENNReal) (hC : C ≠ ⊤) :
    ∃ k : ℕ, C * mm1Cond (k, k + 1) <
      weightedCongestion mm1Pi natGeodesic (fun _ => 1) (k, k + 1) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (8 * C.toReal)
  refine ⟨k, ?_⟩
  have hmem : (k, k + 1) ∈ natGeodesic 0 (k + 1) :=
    (mem_natGeodesic_up k 0 (k + 1)).mpr ⟨Nat.zero_le k, Nat.lt_succ_self k⟩
  have hle : mm1Pi 0 * mm1Pi (k + 1) * pathWeight (fun _ => 1) (natGeodesic 0 (k + 1)) ≤
      weightedCongestion mm1Pi natGeodesic (fun _ => 1) (k, k + 1) := by
    unfold weightedCongestion
    refine le_trans ?_ (ENNReal.le_tsum 0)
    refine le_trans ?_ (ENNReal.le_tsum (k + 1))
    simp [hmem]
  have hterm : mm1Pi 0 * mm1Pi (k + 1) * pathWeight (fun _ => 1) (natGeodesic 0 (k + 1)) =
      ((9 / 64 : ENNReal) * ((k + 1 : ℕ) : ENNReal)) * mm1Cond (k, k + 1) := by
    rw [pathWeight_unweighted_zero_succ]
    unfold mm1Pi mm1Cond
    simp only [↓reduceIte, pow_zero, mul_one, pow_succ]
    calc (3 / 4 : ENNReal) * ((3 / 4 : ENNReal) * ((1 / 4 : ENNReal) ^ k * (1 / 4 : ENNReal))) *
          ↑(k + 1)
        = (3 / 4 : ENNReal) * ((3 / 4 : ENNReal) * (1 / 4 : ENNReal)) * ↑(k + 1) *
          (1 / 4 : ENNReal) ^ k := by ring
      _ = (9 / 64 : ENNReal) * ↑(k + 1) * (1 / 4 : ENNReal) ^ k := by
          rw [ennreal_three_quarter_sq_quarter]
  have hClt : C < (9 / 64 : ENNReal) * ((k + 1 : ℕ) : ENNReal) := by
    have hreal : C.toReal < (9 / 64 : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      have hk' : 8 * C.toReal < (k : ℝ) := hk
      have hCnn : 0 ≤ C.toReal := ENNReal.toReal_nonneg
      push_cast
      linarith
    have hof := (ENNReal.ofReal_lt_ofReal_iff
      (by positivity : (0 : ℝ) < (9 / 64 : ℝ) * ((k + 1 : ℕ) : ℝ))).mpr hreal
    rw [ENNReal.ofReal_toReal hC, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast] at hof
    simpa using hof
  have hcond_pos : mm1Cond (k, k + 1) ≠ 0 := by
    unfold mm1Cond
    simp only [↓reduceIte]
    exact pow_ne_zero k (by norm_num)
  have hcond_top : mm1Cond (k, k + 1) ≠ ⊤ := by
    unfold mm1Cond
    simp only [↓reduceIte]
    exact ENNReal.pow_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
  have hstrict : C * mm1Cond (k, k + 1) <
      ((9 / 64 : ENNReal) * ((k + 1 : ℕ) : ENNReal)) * mm1Cond (k, k + 1) := by
    rw [mul_comm C, mul_comm ((9 / 64 : ENNReal) * _)]
    exact ENNReal.mul_lt_mul_right hcond_pos hcond_top hClt
  rw [← hterm] at hstrict
  exact lt_of_lt_of_le hstrict hle

private lemma sum_pow_two_range (x : ℕ) :
    ∀ m : ℕ, ((List.range m).map (fun i => (2 : ENNReal) ^ (x + i))).sum ≤ (2 : ENNReal) ^ (x + m)
  | 0 => by simp
  | m + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      calc ((List.range m).map (fun i => (2 : ENNReal) ^ (x + i))).sum + (2 : ENNReal) ^ (x + m)
          ≤ (2 : ENNReal) ^ (x + m) + (2 : ENNReal) ^ (x + m) := by
            have ih := sum_pow_two_range x m
            gcongr
        _ = (2 : ENNReal) ^ (x + m) * 2 := by rw [mul_two]
        _ = (2 : ENNReal) ^ (x + (m + 1)) := by rw [← pow_succ, Nat.add_assoc]

private lemma pathWeight_mm1Weight_le_up {x y : ℕ} (hxy : x ≤ y) :
    pathWeight mm1Weight (natGeodesic x y) ≤ (2 : ENNReal) ^ y := by
  unfold pathWeight natGeodesic mm1Weight
  simp only [hxy, ↓reduceIte, List.map_map]
  have hmap : List.map ((fun e : ℕ × ℕ => (2 : ENNReal) ^ min e.1 e.2) ∘
      fun i => (x + i, x + i + 1)) (List.range (y - x)) =
      (List.range (y - x)).map (fun i => (2 : ENNReal) ^ (x + i)) := by
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    have hmin : min (x + i) (x + i + 1) = x + i := by omega
    rw [hmin]
  rw [hmap]
  have h := sum_pow_two_range x (y - x)
  rwa [Nat.add_sub_of_le hxy] at h

private lemma pathWeight_mm1Weight_le_down {x y : ℕ} (hyx : y < x) :
    pathWeight mm1Weight (natGeodesic x y) ≤ (2 : ENNReal) ^ x := by
  unfold pathWeight natGeodesic mm1Weight
  have hnot : ¬ x ≤ y := by omega
  simp only [hnot, ↓reduceIte, List.map_map]
  have hrev : ∀ m : ℕ, ((List.range m).map (fun i => (2 : ENNReal) ^ (y + m - i - 1))).sum ≤
      (2 : ENNReal) ^ (y + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        have hhead : y + (m + 1) - 0 - 1 = y + m := by omega
        rw [hhead]
        have htail : List.map ((fun i => (2 : ENNReal) ^ (y + (m + 1) - i - 1)) ∘ Nat.succ)
            (List.range m) = (List.range m).map (fun i => (2 : ENNReal) ^ (y + m - i - 1)) := by
          apply List.map_congr_left
          intro i _
          simp only [Function.comp_apply]
          have : y + (m + 1) - (i + 1) - 1 = y + m - i - 1 := by omega
          rw [this]
        rw [htail]
        calc (2 : ENNReal) ^ (y + m) +
              ((List.range m).map (fun i => (2 : ENNReal) ^ (y + m - i - 1))).sum
            ≤ (2 : ENNReal) ^ (y + m) + (2 : ENNReal) ^ (y + m) := by gcongr
          _ = (2 : ENNReal) ^ (y + m) * 2 := by rw [mul_two]
          _ = (2 : ENNReal) ^ (y + (m + 1)) := by rw [← pow_succ, Nat.add_assoc]
  have hmap : List.map ((fun e : ℕ × ℕ => (2 : ENNReal) ^ min e.1 e.2) ∘
      fun i => (x - i, x - i - 1)) (List.range (x - y)) =
      (List.range (x - y)).map (fun i => (2 : ENNReal) ^ (x - i - 1)) := by
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    have hmin : min (x - i) (x - i - 1) = x - i - 1 := by omega
    rw [hmin]
  rw [hmap]
  have h := hrev (x - y)
  have h1 : y + (x - y) = x := by omega
  rwa [h1] at h

private lemma tsum_ite_gt (g : ℕ → ENNReal) (k : ℕ) :
    (∑' y : ℕ, if k < y then g y else 0) = ∑' j : ℕ, g (k + 1 + j) := by
  have h1 : (∑' j : ℕ, if k < k + 1 + j then g (k + 1 + j) else 0) =
      ∑' y : ℕ, if k < y then g y else 0 := by
    exact Function.Injective.tsum_eq (g := fun j : ℕ => k + 1 + j)
      (f := fun y : ℕ => if k < y then g y else 0) (by intro i j hij; dsimp only at hij; omega) (by
      intro y hy
      simp only [Set.mem_range]
      by_contra h
      apply hy
      have hle : ¬ k < y := fun hlt => h ⟨y - (k + 1), by omega⟩
      simp [hle])
  rw [← h1]
  congr 1; ext j
  have hlt : k < k + 1 + j := by omega
  simp [hlt]

private lemma tsum_mm1_tail (k : ℕ) :
    (∑' y : ℕ, if k < y then mm1Pi y * (2 : ENNReal) ^ y else 0) =
      (3 / 4 : ENNReal) * (1 / 2 : ENNReal) ^ k := by
  rw [tsum_ite_gt (fun y => mm1Pi y * (2 : ENNReal) ^ y) k]
  have hterm : ∀ j : ℕ, mm1Pi (k + 1 + j) * (2 : ENNReal) ^ (k + 1 + j) =
      ((3 / 4 : ENNReal) * (1 / 2 : ENNReal) ^ (k + 1)) * (1 / 2 : ENNReal) ^ j := by
    intro j
    unfold mm1Pi
    have hpow : (1 / 4 : ENNReal) ^ (k + 1 + j) * (2 : ENNReal) ^ (k + 1 + j) =
        (1 / 2 : ENNReal) ^ (k + 1 + j) := by
      rw [← mul_pow, ennreal_quarter_mul_two]
    rw [mul_assoc, hpow, pow_add, ← mul_assoc]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ennreal_one_sub_half, pow_succ, mul_assoc,
    mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (ENNReal.div_ne_top (by norm_num) (by norm_num)),
    mul_one]

private lemma mm1_weight_mul_cond (k : ℕ) :
    (2 : ENNReal) ^ k * (1 / 4 : ENNReal) ^ k = (1 / 2 : ENNReal) ^ k := by
  rw [← mul_pow, mul_comm, ennreal_quarter_mul_two]

private lemma mm1_weighted_congestion_bound (e : ℕ × ℕ) :
    weightedCongestion mm1Pi natGeodesic mm1Weight e ≤
      (3 / 4 : ENNReal) * mm1Weight e * mm1Cond e := by
  rcases e with ⟨u, v⟩
  by_cases h1 : v = u + 1
  · subst h1
    have hbound : weightedCongestion mm1Pi natGeodesic mm1Weight (u, u + 1) ≤
        ∑' x : ℕ, ∑' y : ℕ, if u < y then mm1Pi x * mm1Pi y * (2 : ENNReal) ^ y else 0 := by
      unfold weightedCongestion
      apply ENNReal.tsum_le_tsum; intro x
      apply ENNReal.tsum_le_tsum; intro y
      by_cases hmem : (u, u + 1) ∈ natGeodesic x y
      · have hxy : x ≤ u ∧ u < y := (mem_natGeodesic_up u x y).mp hmem
        simp only [hmem, hxy.2, ↓reduceIte]
        have hle : x ≤ y := by omega
        have hw := pathWeight_mm1Weight_le_up hle
        gcongr
      · simp only [hmem, ↓reduceIte]
        exact bot_le
    have hprod : (∑' x : ℕ, ∑' y : ℕ, if u < y then mm1Pi x * mm1Pi y * (2 : ENNReal) ^ y else 0) =
        (∑' x : ℕ, mm1Pi x) * (∑' y : ℕ, if u < y then mm1Pi y * (2 : ENNReal) ^ y else 0) := by
      rw [← ENNReal.tsum_mul_right]
      congr 1; ext x
      rw [← ENNReal.tsum_mul_left]
      congr 1; ext y
      split_ifs <;> ring
    have hrhs : (3 / 4 : ENNReal) * mm1Weight (u, u + 1) * mm1Cond (u, u + 1) =
        (3 / 4 : ENNReal) * (1 / 2 : ENNReal) ^ u := by
      unfold mm1Weight mm1Cond
      have hmin : min u (u + 1) = u := by omega
      simp only [↓reduceIte, hmin, mul_assoc]
      rw [mm1_weight_mul_cond]
    rw [hprod, tsum_mm1Pi, one_mul, tsum_mm1_tail, ← hrhs] at hbound
    exact hbound
  · by_cases h2 : u = v + 1
    · subst h2
      have hbound : weightedCongestion mm1Pi natGeodesic mm1Weight (v + 1, v) ≤
          ∑' x : ℕ, ∑' y : ℕ, if v < x then mm1Pi x * mm1Pi y * (2 : ENNReal) ^ x else 0 := by
        unfold weightedCongestion
        apply ENNReal.tsum_le_tsum; intro x
        apply ENNReal.tsum_le_tsum; intro y
        by_cases hmem : (v + 1, v) ∈ natGeodesic x y
        · have hyx : y ≤ v ∧ v < x := (mem_natGeodesic_down v x y).mp hmem
          simp only [hmem, hyx.2, ↓reduceIte]
          have hw := pathWeight_mm1Weight_le_down (by omega : y < x)
          gcongr
        · simp only [hmem, ↓reduceIte]
          exact bot_le
      have hprod : (∑' x : ℕ, ∑' y : ℕ, if v < x then mm1Pi x * mm1Pi y * (2 : ENNReal) ^ x else 0) =
          (∑' y : ℕ, mm1Pi y) * (∑' x : ℕ, if v < x then mm1Pi x * (2 : ENNReal) ^ x else 0) := by
        rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_right]
        congr 1; ext y
        rw [← ENNReal.tsum_mul_left]
        congr 1; ext x
        split_ifs <;> ring
      have hrhs : (3 / 4 : ENNReal) * mm1Weight (v + 1, v) * mm1Cond (v + 1, v) =
          (3 / 4 : ENNReal) * (1 / 2 : ENNReal) ^ v := by
        unfold mm1Weight mm1Cond
        have hmin : min (v + 1) v = v := by omega
        have hne : ¬ v = v + 1 + 1 := by omega
        simp only [hne, ↓reduceIte, hmin, mul_assoc]
        rw [mm1_weight_mul_cond]
      rw [hprod, tsum_mm1Pi, one_mul, tsum_mm1_tail, ← hrhs] at hbound
      exact hbound
    · unfold weightedCongestion
      calc _ ≤ ∑' _x : ℕ, ∑' _y : ℕ, (0 : ENNReal) := by
            apply ENNReal.tsum_le_tsum; intro x
            apply ENNReal.tsum_le_tsum; intro y
            simp [not_mem_natGeodesic_other h1 h2 x y]
        _ = 0 := by simp
        _ ≤ _ := bot_le

private lemma mm1_poincare_inequality (f : ℕ → ℝ) :
    varianceSum mm1Pi f ≤ (3 / 4 : ENNReal) * dirichletSum mm1Cond f := by
  refine countable_canonical_path_poincare ℕ mm1Pi mm1Cond natGeodesic mm1Weight (3 / 4 : ENNReal)
    natGeodesic_isPath_and_nodup ?_ mm1_weighted_congestion_bound f
  intro e
  unfold mm1Weight
  exact ⟨ENNReal.pow_pos (by norm_num) _, ENNReal.pow_ne_top (by norm_num)⟩

end MM1Chain

end OMA.P_mo_449694

theorem OMA.solution : type_of% @OMA.S_mo_449694.main :=
  ⟨OMA.P_mo_449694.countable_canonical_path_poincare,
   ⟨OMA.P_mo_449694.tsum_mm1Pi, OMA.P_mo_449694.mm1Cond_symm⟩,
   OMA.P_mo_449694.unweighted_congestion_unbounded,
   ⟨OMA.P_mo_449694.mm1_weighted_congestion_bound, OMA.P_mo_449694.mm1_poincare_inequality⟩⟩
