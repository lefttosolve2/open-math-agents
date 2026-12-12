import OMAStatements.S_mo_394469

namespace OMA_mo_394469

open OMA.S_mo_394469

section Helpers

private lemma phiEval_one (d : ℕ) : phiEval d 1 = (d : ℤ) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [phiEval, ih, one_pow]
    push_cast
    ring

private lemma prodPhiEval_one (ds : List ℕ) : prodPhiEval ds 1 = (listProd ds : ℤ) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [prodPhiEval, listProd, phiEval_one, ih]
    push_cast
    ring

private lemma secNumEval_one (es : List ℕ) : secNumEval es 1 = (es.length : ℤ) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [secNumEval, List.length_cons, ih, one_pow]
    push_cast
    ring

private lemma listGcd_dvd_m (m : ℕ) (ws : List ℕ) : listGcd m ws ∣ m := by
  induction ws with
  | nil => exact dvd_refl m
  | cons w ws ih =>
    simp only [listGcd]
    exact dvd_trans (Nat.gcd_dvd_right w (listGcd m ws)) ih

private lemma listGcd_pos (m : ℕ) (hm : 0 < m) (ws : List ℕ) : 0 < listGcd m ws :=
  Nat.pos_of_dvd_of_pos (listGcd_dvd_m m ws) hm

private lemma all_mul_dvd_iff (m r : ℕ) (ws : List ℕ) :
    ws.all (fun w => decide (r * w % m = 0)) = true ↔ m ∣ r * listGcd m ws := by
  induction ws with
  | nil =>
    simp only [List.all_nil, listGcd, true_iff]
    exact ⟨r, by ring⟩
  | cons w ws ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq, ih, listGcd]
    rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.gcd_mul_left, Nat.dvd_gcd_iff]

private lemma filter_range_dvd_len (q g : ℕ) (hq : 0 < q) :
    ((List.range (g * q)).filter (fun r => decide (q ∣ r))).length = g := by
  induction g with
  | zero => simp
  | succ g ih =>
    have hmul : (g + 1) * q = g * q + q := by ring
    rw [hmul, List.range_add, List.filter_append, List.length_append, ih]
    have htail :
        ((List.map (fun x => g * q + x) (List.range q)).filter (fun r => decide (q ∣ r))).length = 1 := by
      have hq' : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      rcases hq' with ⟨q', rfl⟩
      rw [List.range_succ_eq_map, List.map_cons, List.filter_cons]
      have h0 : decide (q' + 1 ∣ g * (q' + 1) + 0) = true := by
        rw [decide_eq_true_eq]
        exact ⟨g, by ring⟩
      simp only [h0, ite_true, List.length_cons]
      have hrest :
          ((List.map (fun x => g * (q' + 1) + x) (List.map Nat.succ (List.range q'))).filter
            (fun r => decide (q' + 1 ∣ r))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr
        simp only [List.mem_map, List.mem_range] at hr
        rcases hr with ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        rw [decide_eq_true_eq]
        intro hdvd
        have hmod : (g * (q' + 1) + (k + 1)) % (q' + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have hmod2 : (g * (q' + 1) + (k + 1)) % (q' + 1) = k + 1 := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hrest]
      rfl
    rw [htail]

private def sumList : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + sumList xs

private lemma sumList_append (l₁ l₂ : List ℕ) :
    sumList (l₁ ++ l₂) = sumList l₁ + sumList l₂ := by
  induction l₁ with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [List.cons_append, sumList, ih]
    omega

private lemma sumList_const (l : List α) (c : ℕ) :
    sumList (l.map (fun _ => c)) = l.length * c := by
  induction l with
  | nil => simp [sumList]
  | cons _ xs ih =>
    simp only [List.map_cons, sumList, List.length_cons, ih]
    ring

private lemma sumList_congr {α : Type} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x = g x) :
    sumList (l.map f) = sumList (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumList]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private lemma sumList_range_shift (d r₀ : ℕ) (f : ℕ → ℕ) (_hd : 0 < d) (hr₀ : r₀ < d) :
    sumList ((List.range d).map (fun r => f ((r + r₀) % d))) =
      sumList ((List.range d).map f) := by
  have hr1 : List.range d = List.range (d - r₀) ++ (List.range r₀).map (fun x => (d - r₀) + x) := by
    have hsplit : d = (d - r₀) + r₀ := by omega
    conv_lhs => rw [hsplit]
    exact List.range_add
  have hr2 : List.range d = List.range r₀ ++ (List.range (d - r₀)).map (fun x => r₀ + x) := by
    have hsplit : d = r₀ + (d - r₀) := by omega
    conv_lhs => rw [hsplit]
    exact List.range_add
  have hL :
      sumList ((List.range d).map (fun r => f ((r + r₀) % d))) =
        sumList ((List.range (d - r₀)).map (fun r => f ((r + r₀) % d))) +
        sumList (((List.range r₀).map (fun x => (d - r₀) + x)).map (fun r => f ((r + r₀) % d))) := by
    conv_lhs => rw [hr1]
    rw [List.map_append, sumList_append]
  have hR :
      sumList ((List.range d).map f) =
        sumList ((List.range r₀).map f) +
        sumList (((List.range (d - r₀)).map (fun x => r₀ + x)).map f) := by
    conv_lhs => rw [hr2]
    rw [List.map_append, sumList_append]
  have h1 :
      sumList ((List.range (d - r₀)).map (fun r => f ((r + r₀) % d))) =
        sumList (((List.range (d - r₀)).map (fun x => r₀ + x)).map f) := by
    rw [List.map_map]
    apply sumList_congr
    intro r hr
    rw [List.mem_range] at hr
    have hlt : r + r₀ < d := by omega
    simp only [Function.comp_apply, Nat.mod_eq_of_lt hlt]
    congr 1
    omega
  have h2 :
      sumList (((List.range r₀).map (fun x => (d - r₀) + x)).map (fun r => f ((r + r₀) % d))) =
        sumList ((List.range r₀).map f) := by
    rw [List.map_map]
    apply sumList_congr
    intro k hk
    rw [List.mem_range] at hk
    have hadd : ((d - r₀) + k + r₀) % d = k := by
      have heq : (d - r₀) + k + r₀ = d + k := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simp only [Function.comp_apply, hadd]
  rw [hL, hR, h1, h2]
  omega

private lemma bezout_nat : ∀ g' w : ℕ,
    ∃ a b : ℤ, (Nat.gcd w g' : ℤ) = (w : ℤ) * a + (g' : ℤ) * b := by
  intro g'
  induction g' using Nat.strong_induction_on with
  | h g' ih =>
    intro w
    by_cases hg0 : g' = 0
    · subst hg0
      refine ⟨1, 0, ?_⟩
      simp
    · have hgpos : 0 < g' := Nat.pos_of_ne_zero hg0
      rcases ih (w % g') (Nat.mod_lt w hgpos) g' with ⟨a', b', hab⟩
      have hgcd : Nat.gcd w g' = Nat.gcd g' (w % g') := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      refine ⟨b', a' - (w / g' : ℤ) * b', ?_⟩
      rw [hgcd, hab]
      have hdm : (w : ℤ) = (g' : ℤ) * (w / g' : ℤ) + ((w % g' : ℕ) : ℤ) := by
        have h := Nat.div_add_mod w g'
        have h' : ((g' * (w / g') + w % g' : ℕ) : ℤ) = (w : ℤ) := congrArg Nat.cast h
        push_cast at h'
        omega
      have hrem : ((w % g' : ℕ) : ℤ) = (w : ℤ) - (g' : ℤ) * (w / g' : ℤ) := by omega
      rw [hrem]
      ring

private lemma bezout_nat_mod (w g' u : ℕ) (hg' : 0 < g') (hdvd : Nat.gcd w g' ∣ u) :
    ∃ r₀ : ℕ, (w * r₀) % g' = u % g' := by
  rcases hdvd with ⟨t, rfl⟩
  rcases bezout_nat g' w with ⟨ga, gb, hbez⟩
  let a : ℤ := ga * (t : ℤ)
  let r₀ : ℕ := (a % (g' : ℤ)).toNat
  refine ⟨r₀, ?_⟩
  have hg'Z : (0 : ℤ) < (g' : ℤ) := Int.natCast_pos.mpr hg'
  have hr₀_nonneg : 0 ≤ a % (g' : ℤ) := Int.emod_nonneg a (ne_of_gt hg'Z)
  have hr₀_cast : (r₀ : ℤ) = a % (g' : ℤ) := Int.toNat_of_nonneg hr₀_nonneg
  have hmul : ((Nat.gcd w g' * t : ℕ) : ℤ) =
      (w : ℤ) * a + (g' : ℤ) * (gb * (t : ℤ)) := by
    push_cast
    rw [hbez]
    ring
  have hmodZ : ((w * r₀ : ℕ) : ℤ) % (g' : ℤ) = ((Nat.gcd w g' * t : ℕ) : ℤ) % (g' : ℤ) := by
    rw [hmul, Int.add_mul_emod_self_left]
    push_cast
    rw [hr₀_cast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have h1 : (((w * r₀) % g' : ℕ) : ℤ) = ((w * r₀ : ℕ) : ℤ) % (g' : ℤ) := by
    push_cast; rfl
  have h2 : (((Nat.gcd w g' * t) % g' : ℕ) : ℤ) = ((Nat.gcd w g' * t : ℕ) : ℤ) % (g' : ℤ) := by
    push_cast; rfl
  exact Int.ofNat.inj (h1.trans (hmodZ.trans h2.symm))

private lemma allTuples_length (ds : List ℕ) :
    (allTuples ds).length = listProd ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [allTuples, listProd, List.length_flatMap]
    have hmap : ∀ r ∈ List.range d, ((allTuples ds).map (fun rs => r :: rs)).length = listProd ds := by
      intro r _
      rw [List.length_map, ih]
    have hsum : ∀ l : List ℕ, (∀ r ∈ l, ((allTuples ds).map (fun rs => r :: rs)).length = listProd ds) →
        (l.map (fun r => ((allTuples ds).map (fun rs => r :: rs)).length)).sum = l.length * listProd ds := by
      intro l hl
      induction l with
      | nil => simp
      | cons x xs ihx =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [hl x (List.mem_cons_self ..), ihx (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
        ring
    rw [hsum (List.range d) hmap, List.length_range]

private lemma filter_flatMap_length {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    ((l.flatMap f).filter p).length = sumList (l.map (fun a => ((f a).filter p).length)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons, sumList, ih]

private def fiberCount (m : ℕ) (ws ds : List ℕ) (u : ℕ) : ℕ :=
  ((allTuples ds).filter (fun rs => decide (weightSum ws rs % m = u % m))).length

private lemma fiberCount_cons (m w d : ℕ) (ws ds : List ℕ) (u : ℕ) (hm : 0 < m) :
    fiberCount m (w :: ws) (d :: ds) u =
      sumList ((List.range d).map (fun r =>
        fiberCount m ws ds (u + m - (w * r) % m))) := by
  simp only [fiberCount, allTuples, filter_flatMap_length]
  apply sumList_congr
  intro r _
  rw [List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro rs _
  simp only [Function.comp_apply]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  simp only [weightSum]
  have hlt : (w * r) % m < m := Nat.mod_lt _ hm
  constructor
  · intro h
    have h1 : (w * r + weightSum ws rs + (m - (w * r) % m)) % m =
        (u + (m - (w * r) % m)) % m := by
      rw [Nat.add_mod, h, ← Nat.add_mod]
    have h2 : (w * r + weightSum ws rs + (m - (w * r) % m)) % m = weightSum ws rs % m := by
      have hdiv : w * r = m * (w * r / m) + (w * r) % m := (Nat.div_add_mod (w * r) m).symm
      have hrew : w * r + weightSum ws rs + (m - (w * r) % m) =
          m * (w * r / m + 1) + weightSum ws rs := by
        have hstep : m * (w * r / m + 1) = m * (w * r / m) + m := by ring
        omega
      rw [hrew, Nat.mul_add_mod]
    have h3 : u + (m - (w * r) % m) = u + m - (w * r) % m := by omega
    rw [← h2, h1, h3]
  · intro h
    have h3 : u + m - (w * r) % m = u + (m - (w * r) % m) := by omega
    rw [h3] at h
    have h1 : (weightSum ws rs + (w * r) % m) % m =
        (u + (m - (w * r) % m) + (w * r) % m) % m := by
      rw [Nat.add_mod, h, ← Nat.add_mod]
    have h2 : (u + (m - (w * r) % m) + (w * r) % m) % m = u % m := by
      have hrew : u + (m - (w * r) % m) + (w * r) % m = u + m := by omega
      rw [hrew, Nat.add_mod_right]
    have h4 : (weightSum ws rs + (w * r) % m) % m = (w * r + weightSum ws rs) % m := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]
    rw [← h4, h1, h2]

private lemma fiberCount_spec (m : ℕ) (hm : 0 < m) (ws ds : List ℕ)
    (hvalid : ValidPrimaryDegs m ws ds) :
    (∀ u : ℕ, listGcd m ws ∣ u → fiberCount m ws ds u = fiberCount m ws ds 0) ∧
    (∀ u : ℕ, ¬ (listGcd m ws ∣ u) → fiberCount m ws ds u = 0) := by
  induction ws generalizing ds with
  | nil =>
    cases ds with
    | nil =>
      constructor
      · intro u hu
        simp only [listGcd] at hu
        simp [fiberCount, allTuples, weightSum, Nat.mod_eq_zero_of_dvd hu]
      · intro u hu
        simp only [listGcd] at hu
        have hne : 0 ≠ u % m := by
          intro h0
          exact hu (Nat.dvd_of_mod_eq_zero h0.symm)
        simp [fiberCount, allTuples, weightSum, hne]
    | cons _ _ => cases hvalid
  | cons w ws ih =>
    cases ds with
    | nil => cases hvalid
    | cons d ds =>
      rcases hvalid with ⟨hdpos, hmdvd, hrest⟩
      rcases ih ds hrest with ⟨ih_eq, ih_zero⟩
      set g' := listGcd m ws with hg'_def
      have hg'dvd_m : g' ∣ m := listGcd_dvd_m m ws
      have hg'pos : 0 < g' := listGcd_pos m hm ws
      have hg'dvd_dw : g' ∣ d * w := dvd_trans hg'dvd_m hmdvd
      have hrem_dvd : ∀ u r : ℕ,
          (g' ∣ (u + m - (w * r) % m)) ↔ (u % g' = (w * r) % g') := by
        intro u r
        have hlt : (w * r) % m < m := Nat.mod_lt _ hm
        have hmod_g' : ((w * r) % m) % g' = (w * r) % g' := Nat.mod_mod_of_dvd (w * r) hg'dvd_m
        have hdiv_m : m = g' * (m / g') := (Nat.mul_div_cancel' hg'dvd_m).symm
        constructor
        · intro h
          have h0 : (u + m - (w * r) % m) % g' = 0 := Nat.mod_eq_zero_of_dvd h
          have h1 : (u + m - (w * r) % m + (w * r) % m) % g' = ((w * r) % m) % g' := by
            rw [Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod]
          have h2 : u + m - (w * r) % m + (w * r) % m = u + m := by omega
          rw [h2, hmod_g'] at h1
          rw [hdiv_m, Nat.add_mul_mod_self_left] at h1
          exact h1
        · intro h
          apply Nat.dvd_of_mod_eq_zero
          have h2 : u + m - (w * r) % m + (w * r) % m = u + m := by omega
          have hsum : (u + m - (w * r) % m + (w * r) % m) % g' = ((w * r) % m) % g' := by
            rw [h2, hmod_g', ← h]
            conv_lhs => rw [hdiv_m]
            exact Nat.add_mul_mod_self_left u g' (m / g')
          have hlt1 : (u + m - (w * r) % m) % g' < g' := Nat.mod_lt _ hg'pos
          have hlt2 : ((w * r) % m) % g' < g' := Nat.mod_lt _ hg'pos
          rw [Nat.add_mod] at hsum
          by_cases hle : (u + m - (w * r) % m) % g' + ((w * r) % m) % g' < g'
          · rw [Nat.mod_eq_of_lt hle] at hsum
            omega
          · have hsub : ((u + m - (w * r) % m) % g' + ((w * r) % m) % g') % g' =
                (u + m - (w * r) % m) % g' + ((w * r) % m) % g' - g' := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at hsum
            omega
      constructor
      · intro u hu
        simp only [listGcd] at hu
        rw [← hg'_def] at hu
        rcases bezout_nat_mod w g' u hg'pos hu with ⟨r₀, hr₀⟩
        have hr₀_mod : (w * (r₀ % d)) % g' = u % g' := by
          have hdiv : r₀ = d * (r₀ / d) + r₀ % d := (Nat.div_add_mod r₀ d).symm
          have hmul : w * r₀ = (d * w) * (r₀ / d) + w * (r₀ % d) := by
            conv_lhs => rw [hdiv]
            ring
          rcases hg'dvd_dw with ⟨k, hk⟩
          rw [hmul, hk] at hr₀
          have hrew : g' * k * (r₀ / d) + w * (r₀ % d) = g' * (k * (r₀ / d)) + w * (r₀ % d) := by
            ring
          rw [hrew, Nat.mul_add_mod] at hr₀
          exact hr₀
        rw [fiberCount_cons m w d ws ds u hm, fiberCount_cons m w d ws ds 0 hm]
        rw [← sumList_range_shift d (r₀ % d)
          (fun r => fiberCount m ws ds (u + m - (w * r) % m)) hdpos (Nat.mod_lt r₀ hdpos)]
        apply sumList_congr
        intro r _
        have hshift_mod : (w * ((r + r₀ % d) % d)) % g' = (w * r + u) % g' := by
          have hdiv : r + r₀ % d = d * ((r + r₀ % d) / d) + (r + r₀ % d) % d :=
            (Nat.div_add_mod (r + r₀ % d) d).symm
          have hmul : w * (r + r₀ % d) =
              (d * w) * ((r + r₀ % d) / d) + w * ((r + r₀ % d) % d) := by
            conv_lhs => rw [hdiv]
            ring
          rcases hg'dvd_dw with ⟨k, hk⟩
          have hmod1 : (w * (r + r₀ % d)) % g' = (w * ((r + r₀ % d) % d)) % g' := by
            rw [hmul, hk]
            have hrew : g' * k * ((r + r₀ % d) / d) + w * ((r + r₀ % d) % d) =
                g' * (k * ((r + r₀ % d) / d)) + w * ((r + r₀ % d) % d) := by ring
            rw [hrew, Nat.mul_add_mod]
          rw [← hmod1, Nat.mul_add, Nat.add_mod, hr₀_mod, ← Nat.add_mod]
        by_cases h0 : g' ∣ (0 + m - (w * r) % m)
        · have hwr0 : (w * r) % g' = 0 := by
            have h := (hrem_dvd 0 r).mp h0
            simpa using h.symm
          have hu_dvd : g' ∣ (u + m - (w * ((r + r₀ % d) % d)) % m) := by
            rw [hrem_dvd, hshift_mod, Nat.add_mod, hwr0, Nat.zero_add, Nat.mod_mod]
          rw [ih_eq _ hu_dvd, ih_eq _ h0]
        · have hwr_ne : (w * r) % g' ≠ 0 := by
            intro hwr0
            apply h0
            rw [hrem_dvd, Nat.zero_mod, hwr0]
          have hu_ndvd : ¬ (g' ∣ (u + m - (w * ((r + r₀ % d) % d)) % m)) := by
            intro hu_dvd
            have heq := (hrem_dvd u ((r + r₀ % d) % d)).mp hu_dvd
            rw [hshift_mod] at heq
            have hlt1 : (w * r) % g' < g' := Nat.mod_lt _ hg'pos
            have hlt2 : u % g' < g' := Nat.mod_lt _ hg'pos
            rw [Nat.add_mod] at heq
            by_cases hlt : (w * r) % g' + u % g' < g'
            · rw [Nat.mod_eq_of_lt hlt] at heq
              exact hwr_ne (by omega)
            · have hsub : ((w * r) % g' + u % g') % g' = (w * r) % g' + u % g' - g' := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hsub] at heq
              exact hwr_ne (by omega)
          rw [ih_zero _ hu_ndvd, ih_zero _ h0]
      · intro u hu
        simp only [listGcd] at hu
        rw [← hg'_def] at hu
        rw [fiberCount_cons m w d ws ds u hm]
        have hall0 : ∀ r ∈ List.range d, fiberCount m ws ds (u + m - (w * r) % m) = 0 := by
          intro r _
          apply ih_zero
          intro hdvd
          have hmod := (hrem_dvd u r).mp hdvd
          have hg_dvd_g' : Nat.gcd w g' ∣ g' := Nat.gcd_dvd_right w g'
          have hg_dvd_w : Nat.gcd w g' ∣ w := Nat.gcd_dvd_left w g'
          have hu_mod : u % Nat.gcd w g' = 0 := by
            have h1 : u % Nat.gcd w g' = (u % g') % Nat.gcd w g' :=
              (Nat.mod_mod_of_dvd u hg_dvd_g').symm
            rw [h1, hmod, Nat.mod_mod_of_dvd (w * r) hg_dvd_g']
            exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hg_dvd_w r)
          exact hu (Nat.dvd_of_mod_eq_zero hu_mod)
        rw [sumList_congr (List.range d) _ (fun _ => 0) hall0, sumList_const]
        ring

private lemma sum_fiberCount_eq_len (m : ℕ) (hm : 0 < m) (ws ds : List ℕ) :
    sumList ((List.range m).map (fiberCount m ws ds)) = (allTuples ds).length := by
  have hgen : ∀ l : List (List ℕ),
      sumList ((List.range m).map (fun u =>
        (l.filter (fun rs => decide (weightSum ws rs % m = u % m))).length)) = l.length := by
    intro l
    induction l with
    | nil =>
      simp only [List.filter_nil, List.length_nil]
      rw [sumList_const]
      ring
    | cons x xs ih =>
      have hstep : ∀ u ∈ List.range m,
          (((x :: xs).filter (fun rs => decide (weightSum ws rs % m = u % m))).length) =
            (if weightSum ws x % m = u then 1 else 0) +
            (xs.filter (fun rs => decide (weightSum ws rs % m = u % m))).length := by
        intro u hu
        rw [List.mem_range] at hu
        simp only [List.filter_cons, Nat.mod_eq_of_lt hu]
        by_cases heq : weightSum ws x % m = u
        · simp [heq]; omega
        · simp [heq]
      rw [sumList_congr (List.range m) _ _ hstep]
      have hadd : ∀ (ks : List ℕ) (f g : ℕ → ℕ),
          sumList (ks.map (fun u => f u + g u)) = sumList (ks.map f) + sumList (ks.map g) := by
        intro ks f g
        induction ks with
        | nil => rfl
        | cons k ks' ihk =>
          simp only [List.map_cons, sumList, ihk]
          omega
      rw [hadd, ih]
      have hkronecker : ∀ (n a : ℕ), a < n →
          sumList ((List.range n).map (fun u => if a = u then 1 else 0)) = 1 := by
        intro n
        induction n with
        | zero => intro a ha; omega
        | succ n ihn =>
          intro a ha
          rw [List.range_succ, List.map_append, sumList_append]
          simp only [List.map_cons, List.map_nil, sumList]
          by_cases hlt : a < n
          · rw [ihn a hlt]
            have hne : a ≠ n := by omega
            simp [hne]
          · have heq : a = n := by omega
            subst heq
            have hzero : sumList ((List.range a).map (fun u => if a = u then 1 else 0)) = 0 := by
              rw [sumList_congr (List.range a) _ (fun _ => 0) (fun u hu => by
                rw [List.mem_range] at hu
                have hne : a ≠ u := by omega
                simp [hne]), sumList_const]
              ring
            rw [hzero]
            simp
      rw [hkronecker m (weightSum ws x % m) (Nat.mod_lt _ hm)]
      simp only [List.length_cons]
      omega
  exact hgen (allTuples ds)

private lemma sum_multiples_const_aux (g c q : ℕ) (hg : 0 < g) :
    sumList ((List.range (q * g)).map (fun u => if g ∣ u then c else 0)) = q * c := by
  induction q with
  | zero => simp [sumList]
  | succ q ih =>
    have hrew : (q + 1) * g = q * g + g := by ring
    rw [hrew, List.range_add, List.map_append, sumList_append, ih]
    have htail :
        sumList (((List.range g).map (fun x => q * g + x)).map (fun u => if g ∣ u then c else 0)) = c := by
      have hg' : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      rcases hg' with ⟨g', rfl⟩
      rw [List.range_succ_eq_map, List.map_cons, List.map_cons, sumList]
      have h0 : g' + 1 ∣ q * (g' + 1) + 0 := ⟨q, by ring⟩
      rw [if_pos h0]
      have hrest :
          sumList (((List.map Nat.succ (List.range g')).map (fun x => q * (g' + 1) + x)).map
            (fun u => if g' + 1 ∣ u then c else 0)) = 0 := by
        rw [List.map_map, List.map_map]
        rw [sumList_congr (List.range g') _ (fun _ => 0) (fun k hk => by
          rw [List.mem_range] at hk
          simp only [Function.comp_apply]
          have hndvd : ¬ (g' + 1 ∣ q * (g' + 1) + (k + 1)) := by
            intro h
            have h1 : (q * (g' + 1) + (k + 1)) % (g' + 1) = 0 := Nat.mod_eq_zero_of_dvd h
            have h2 : (q * (g' + 1) + (k + 1)) % (g' + 1) = k + 1 := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            omega
          simp [hndvd]), sumList_const]
        ring
      rw [hrest]
      omega
    rw [htail]
    ring

private lemma sum_multiples_const (m g c : ℕ) (hg : 0 < g) (hdvd : g ∣ m) :
    sumList ((List.range m).map (fun u => if g ∣ u then c else 0)) = (m / g) * c := by
  have hmul : m = (m / g) * g := by
    rw [Nat.mul_comm, Nat.mul_div_cancel' hdvd]
  conv_lhs => rw [hmul]
  exact sum_multiples_const_aux g c (m / g) hg

private lemma weightSum_decomp_mod (m : ℕ) (ws ds a : List ℕ)
    (hvalid : ValidPrimaryDegs m ws ds) (ha : a.length = ds.length) :
    weightSum ws a % m = weightSum ws (decompTuple ds a).2 % m := by
  induction ws generalizing ds a with
  | nil =>
    cases ds with
    | nil => simp [weightSum]
    | cons _ _ => cases hvalid
  | cons w ws ih =>
    cases ds with
    | nil => cases hvalid
    | cons d ds =>
      cases a with
      | nil => simp at ha
      | cons x xs =>
        rcases hvalid with ⟨_, hmdvd, hrest⟩
        simp only [List.length_cons, Nat.succ.injEq] at ha
        simp only [decompTuple, weightSum]
        have hdm : x = d * (x / d) + x % d := (Nat.div_add_mod x d).symm
        have hwx : w * x = (d * w) * (x / d) + w * (x % d) := by
          conv_lhs => rw [hdm]
          ring
        rcases hmdvd with ⟨k, hk⟩
        have hwx_mod : (w * x) % m = (w * (x % d)) % m := by
          rw [hwx, hk]
          have hrew : m * k * (x / d) + w * (x % d) = m * (k * (x / d)) + w * (x % d) := by
            ring
          rw [hrew, Nat.mul_add_mod]
        rw [Nat.add_mod, hwx_mod, ih ds xs hrest ha, ← Nat.add_mod]

private lemma listProd_minPrimaryDegs_le (m : ℕ) (ws : List ℕ) :
    listProd (minPrimaryDegs m ws) ≤ m ^ ws.length := by
  induction ws with
  | nil => simp [minPrimaryDegs, listProd]
  | cons w ws ih =>
    simp only [minPrimaryDegs, List.map_cons, listProd, List.length_cons, pow_succ']
    have h1 : m / Nat.gcd m w ≤ m := Nat.div_le_self m _
    exact Nat.mul_le_mul h1 ih

private lemma listProd_minPrimaryDegs_eq (m : ℕ) (ws : List ℕ)
    (hcop : ∀ w ∈ ws, Nat.gcd m w = 1) :
    listProd (minPrimaryDegs m ws) = m ^ ws.length := by
  induction ws with
  | nil => simp [minPrimaryDegs, listProd]
  | cons w ws ih =>
    simp only [minPrimaryDegs, List.map_cons, listProd, List.length_cons, pow_succ']
    rw [hcop w (List.mem_cons_self ..), Nat.div_one]
    change m * listProd (minPrimaryDegs m ws) = m * m ^ ws.length
    rw [ih (fun w' hw' => hcop w' (List.mem_cons_of_mem _ hw'))]

private lemma minPrimaryDegs_valid (m : ℕ) (ws : List ℕ) (hm : 0 < m) :
    ValidPrimaryDegs m ws (minPrimaryDegs m ws) := by
  induction ws with
  | nil => trivial
  | cons w ws ih =>
    simp only [minPrimaryDegs, List.map_cons, ValidPrimaryDegs]
    have hgdvd_m : Nat.gcd m w ∣ m := Nat.gcd_dvd_left m w
    have hgdvd_w : Nat.gcd m w ∣ w := Nat.gcd_dvd_right m w
    have hgpos : 0 < Nat.gcd m w := Nat.pos_of_dvd_of_pos hgdvd_m hm
    have hgle : Nat.gcd m w ≤ m := Nat.le_of_dvd hm hgdvd_m
    refine ⟨Nat.div_pos hgle hgpos, ?_, ih⟩
    rcases hgdvd_w with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hmul : (m / Nat.gcd m w) * (Nat.gcd m w * k) = m * k := by
      calc (m / Nat.gcd m w) * (Nat.gcd m w * k)
          = (m / Nat.gcd m w * Nat.gcd m w) * k := by ring
        _ = m * k := by rw [Nat.div_mul_cancel hgdvd_m]
    calc (m / Nat.gcd m w) * w
        = (m / Nat.gcd m w) * (Nat.gcd m w * k) := congrArg (fun t => (m / Nat.gcd m w) * t) hk
      _ = m * k := hmul

end Helpers

theorem prove_part1 : Part1 := by
  intro gOrd ds es Q R hQ1 hid
  have h1 := hid 1
  rw [secNumEval_one, prodPhiEval_one] at h1
  have h2 : (gOrd : ℤ) * (es.length : ℤ) * Q 1 = (listProd ds : ℤ) * Q 1 := by
    have hsub : (1 : ℤ) - 1 = 0 := rfl
    rw [hsub, zero_mul, add_zero] at h1
    exact h1
  have h3 : (gOrd : ℤ) * (es.length : ℤ) = (listProd ds : ℤ) := mul_right_cancel₀ hQ1 h2
  have h4 : ((gOrd * es.length : ℕ) : ℤ) = (listProd ds : ℤ) := by
    push_cast
    exact h3
  exact Int.ofNat.inj h4

theorem prove_part2 : Part2 := by
  intro m ws ds hm hvalid
  constructor
  · -- Componentwise quotient-remainder decomposition & G-invariance equivalence
    induction ws generalizing ds with
    | nil =>
      cases ds with
      | nil =>
        intro a ha
        cases a with
        | nil =>
          refine ⟨trivial, rfl, Iff.rfl, ?_⟩
          intro q' r' hq' hr' _
          cases q' <;> cases r' <;> simp_all [TupleBounded, decompTuple]
        | cons _ _ => simp at ha
      | cons _ _ => cases hvalid
    | cons w ws ih =>
      cases ds with
      | nil => cases hvalid
      | cons d ds =>
        rcases hvalid with ⟨hdpos, hmdvd, hrest⟩
        intro a ha
        cases a with
        | nil => simp at ha
        | cons x xs =>
          simp only [List.length_cons, Nat.succ.injEq] at ha
          have hih := ih ds hrest xs ha
          dsimp only at hih ⊢
          simp only [decompTuple]
          rcases hih with ⟨hb_tail, hrec_tail, _, huniq_tail⟩
          refine ⟨⟨Nat.mod_lt x hdpos, hb_tail⟩, ?_, ?_, ?_⟩
          · simp only [recombTuple, hrec_tail]
            congr 1
            rw [Nat.mul_comm, Nat.div_add_mod]
          · have hmod := weightSum_decomp_mod m (w :: ws) (d :: ds) (x :: xs)
              ⟨hdpos, hmdvd, hrest⟩ (by simp [ha])
            simp only [decompTuple] at hmod
            rw [hmod]
          · intro q' r' hq' hr' hrec'
            cases q' with
            | nil => simp at hq'
            | cons qh qt =>
              cases r' with
              | nil => cases hr'
              | cons rh rt =>
                simp only [List.length_cons, Nat.succ.injEq] at hq'
                rcases hr' with ⟨hrh, hrt⟩
                simp only [recombTuple, List.cons.injEq] at hrec'
                rcases hrec' with ⟨hhead, htail⟩
                rcases huniq_tail qt rt hq' hrt htail with ⟨rfl, rfl⟩
                have hqeq : qh = x / d := by
                  have hdiv : (qh * d + rh) / d = qh := by
                    rw [Nat.mul_comm qh d, Nat.mul_add_div hdpos, Nat.div_eq_of_lt hrh]
                    omega
                  rw [← hhead, hdiv]
                have hreq : rh = x % d := by
                  have hmod : (qh * d + rh) % d = rh := by
                    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrh]
                  rw [← hhead, hmod]
                exact ⟨by rw [hqeq], by rw [hreq]⟩
  · -- Kernel cardinality = gcd(m, w_1, ..., w_n)
    set g := listGcd m ws with hg_def
    have hgdvd : g ∣ m := listGcd_dvd_m m ws
    have hgpos : 0 < g := listGcd_pos m hm ws
    set q := m / g with hq_def
    have hmul : g * q = m := Nat.mul_div_cancel' hgdvd
    have hqpos : 0 < q := Nat.div_pos (Nat.le_of_dvd hm hgdvd) hgpos
    simp only [kernelCount]
    have hfilt :
        (List.range m).filter (fun r => ws.all (fun w => decide (r * w % m = 0))) =
        (List.range (g * q)).filter (fun r => decide (q ∣ r)) := by
      rw [hmul]
      apply List.filter_congr
      intro r _
      rw [Bool.eq_iff_iff, all_mul_dvd_iff, decide_eq_true_eq, ← hg_def, ← hmul]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have h1 : g * r = g * (q * k) := by
          calc g * r = r * g := by ring
            _ = g * q * k := hk
            _ = g * (q * k) := by ring
        exact Nat.eq_of_mul_eq_mul_left hgpos h1
      · rintro ⟨k, rfl⟩
        exact ⟨k, by ring⟩
    rw [hfilt, filter_range_dvd_len q g hqpos]

theorem prove_part3 : Part3 := by
  refine ⟨?_, ?_, ?_⟩
  · -- Exact constructive fiber-counting theorem: (m / g) * s = ∏ d_i
    intro m ws ds hm hvalid
    rcases fiberCount_spec m hm ws ds hvalid with ⟨heq, hzero⟩
    set g := listGcd m ws with hg_def
    have hgdvd : g ∣ m := listGcd_dvd_m m ws
    have hgpos : 0 < g := listGcd_pos m hm ws
    have hsum1 : sumList ((List.range m).map (fiberCount m ws ds)) = listProd ds := by
      rw [sum_fiberCount_eq_len m hm ws ds, allTuples_length]
    have hsum2 :
        sumList ((List.range m).map (fiberCount m ws ds)) =
          (m / g) * secondaryCount m ws ds := by
      have hcongr : ∀ u ∈ List.range m,
          fiberCount m ws ds u = if g ∣ u then secondaryCount m ws ds else 0 := by
        intro u _
        by_cases hu : g ∣ u
        · rw [if_pos hu, heq u hu]
          rfl
        · rw [if_neg hu, hzero u hu]
      rw [sumList_congr (List.range m) _ _ hcongr,
        sum_multiples_const m g (secondaryCount m ws ds) hgpos hgdvd]
    rw [← hsum2, hsum1]
  · -- Validity of minPrimaryDegs m ws
    intro m ws hm
    exact minPrimaryDegs_valid m ws hm
  · -- Faithful cyclic upper bound s ≤ m^(n - 1) and equality case
    intro m ws hm hlen hfaith
    have hval : ValidPrimaryDegs m ws (minPrimaryDegs m ws) := minPrimaryDegs_valid m ws hm
    have hcount : m * secondaryCount m ws (minPrimaryDegs m ws) =
        listProd (minPrimaryDegs m ws) := by
      rcases fiberCount_spec m hm ws (minPrimaryDegs m ws) hval with ⟨heq, _⟩
      have hsum1 : sumList ((List.range m).map (fiberCount m ws (minPrimaryDegs m ws))) =
          listProd (minPrimaryDegs m ws) := by
        rw [sum_fiberCount_eq_len m hm ws (minPrimaryDegs m ws), allTuples_length]
      have hsum2 :
          sumList ((List.range m).map (fiberCount m ws (minPrimaryDegs m ws))) =
            m * secondaryCount m ws (minPrimaryDegs m ws) := by
        have hcongr : ∀ u ∈ List.range m,
            fiberCount m ws (minPrimaryDegs m ws) u =
              if 1 ∣ u then secondaryCount m ws (minPrimaryDegs m ws) else 0 := by
          intro u _
          rw [if_pos (one_dvd u), heq u (by rw [hfaith]; exact one_dvd u)]
          rfl
        rw [sumList_congr (List.range m) _ _ hcongr,
          sum_multiples_const m 1 (secondaryCount m ws (minPrimaryDegs m ws))
            Nat.zero_lt_one (one_dvd m), Nat.div_one]
      rw [← hsum2, hsum1]
    have hpow : m ^ ws.length = m * m ^ (ws.length - 1) := by
      have h1 : ws.length = (ws.length - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ']
    constructor
    · have hle : m * secondaryCount m ws (minPrimaryDegs m ws) ≤ m * m ^ (ws.length - 1) := by
        rw [hcount, ← hpow]
        exact listProd_minPrimaryDegs_le m ws
      exact Nat.le_of_mul_le_mul_left hle hm
    · intro hcop
      have heq : m * secondaryCount m ws (minPrimaryDegs m ws) = m * m ^ (ws.length - 1) := by
        rw [hcount, listProd_minPrimaryDegs_eq m ws hcop, hpow]
      exact Nat.eq_of_mul_eq_mul_left hm heq

theorem prove_part4 : Part4 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end OMA_mo_394469

theorem OMA.solution : type_of% @OMA.S_mo_394469.main :=
  ⟨OMA_mo_394469.prove_part1, OMA_mo_394469.prove_part2,
   OMA_mo_394469.prove_part3, OMA_mo_394469.prove_part4⟩
