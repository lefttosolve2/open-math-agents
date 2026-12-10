import OMAStatements.S_mo_336630

open OMA.S_mo_336630

namespace OMA.P_mo_336630

-- ============================================================================
-- Section 1: Field Basics & Cuspidal Cubic Normalization (Part 1a)
-- ============================================================================

section FieldSection

variable {k : Type} [CommRing k]

private theorem field_no_zero_divisors (hfield : ∀ x : k, x = 0 ∨ ∃ y : k, x * y = 1) :
    ∀ a b : k, a * b = 0 → a = 0 ∨ b = 0 := by
  intro a b hab
  rcases hfield a with rfl | ⟨y, hy⟩
  · left; rfl
  · right
    calc b = 1 * b := (one_mul b).symm
      _ = (y * a) * b := by rw [mul_comm y a, hy]
      _ = y * (a * b) := mul_assoc _ _ _
      _ = y * 0 := by rw [hab]
      _ = 0 := mul_zero y

private theorem nuCusp_on_cubic (h10 : (1 : k) ≠ 0) (q : Option k) :
    OnCuspidalCubic (nuCusp q) := by
  cases q with
  | none =>
      refine ⟨Or.inr (Or.inl h10), ?_⟩
      change (1 : k) * 1 * 0 = 0 * 0 * 0
      rw [mul_zero, zero_mul, zero_mul]
  | some t =>
      refine ⟨Or.inr (Or.inr h10), ?_⟩
      change (t * t * t) * (t * t * t) * 1 = (t * t) * (t * t) * (t * t)
      rw [mul_one]
      calc (t * t * t) * (t * t * t)
          = (t * t * t) * (t * (t * t)) := by rw [mul_assoc t t t]
        _ = ((t * t * t) * t) * (t * t) := (mul_assoc _ _ _).symm
        _ = ((t * t) * (t * t)) * (t * t) := by rw [mul_assoc (t * t) t t]

private theorem nuCusp_surj (h10 : (1 : k) ≠ 0)
    (hfield : ∀ x : k, x = 0 ∨ ∃ y : k, x * y = 1)
    (p : k × k × k) (hp : OnCuspidalCubic p) :
    ∃ q : Option k, Proj2Eq p (nuCusp q) := by
  rcases p with ⟨x, y, z⟩
  rcases hp with ⟨hnz, heq⟩
  dsimp only at heq
  have hdom := field_no_zero_divisors hfield
  rcases hfield z with rfl | ⟨zinv, hzinv⟩
  · -- z = 0 implies x^3 = 0, so x = 0 and y != 0, giving nuCusp none = (0, 1, 0)
    rw [mul_zero] at heq
    have hx0 : x = 0 := by
      rcases hdom (x * x) x heq.symm with hxx | hx
      · rcases hdom x x hxx with h | h <;> exact h
      · exact hx
    subst hx0
    have hy_ne : y ≠ 0 := by
      rcases hnz with h | h | h
      · exact absurd rfl h
      · exact h
      · exact absurd rfl h
    rcases hfield y with hy0 | ⟨yinv, hyinv⟩
    · exact absurd hy0 hy_ne
    · refine ⟨none, yinv, y, by rw [mul_comm, hyinv], ?_, ?_, ?_⟩
      · exact (mul_zero yinv).symm
      · exact (by rw [mul_comm, hyinv] : (1 : k) = yinv * y)
      · exact (mul_zero yinv).symm
  · -- z != 0: split on x = 0 vs x invertible
    rcases hfield x with rfl | ⟨xinv, hxinv⟩
    · rw [zero_mul, zero_mul] at heq
      have hy0 : y = 0 := by
        rcases hdom (y * y) z heq with hyy | hz0
        · rcases hdom y y hyy with h | h <;> exact h
        · have : (1 : k) = 0 := by rw [← hzinv, hz0, zero_mul]
          exact absurd this h10
      subst hy0
      refine ⟨some 0, zinv, z, by rw [mul_comm, hzinv], ?_, ?_, ?_⟩
      · change (0 : k) * 0 = zinv * 0; rw [zero_mul, mul_zero]
      · change (0 : k) * 0 * 0 = zinv * 0; rw [zero_mul, zero_mul, mul_zero]
      · change (1 : k) = zinv * z; rw [mul_comm, hzinv]
    · let t : k := y * xinv
      have htsq : t * t = zinv * x := by
        calc t * t = (y * xinv) * (y * xinv) := rfl
          _ = (y * y) * (xinv * xinv) := by
              calc (y * xinv) * (y * xinv) = y * (xinv * (y * xinv)) := mul_assoc _ _ _
                _ = y * ((xinv * y) * xinv) := by rw [← mul_assoc xinv]
                _ = y * ((y * xinv) * xinv) := by rw [mul_comm xinv y]
                _ = y * (y * (xinv * xinv)) := by rw [mul_assoc y]
                _ = (y * y) * (xinv * xinv) := (mul_assoc _ _ _).symm
          _ = (zinv * z) * ((y * y) * (xinv * xinv)) := by rw [mul_comm zinv z, hzinv, one_mul]
          _ = zinv * ((y * y * z) * (xinv * xinv)) := by
              calc (zinv * z) * ((y * y) * (xinv * xinv))
                  = zinv * (z * ((y * y) * (xinv * xinv))) := mul_assoc _ _ _
                _ = zinv * ((z * (y * y)) * (xinv * xinv)) := by rw [← mul_assoc z]
                _ = zinv * ((y * y * z) * (xinv * xinv)) := by rw [mul_comm z (y * y)]
          _ = zinv * ((x * x * x) * (xinv * xinv)) := by rw [heq]
          _ = zinv * x := by
              congr 1
              calc (x * x * x) * (xinv * xinv)
                  = x * (x * (x * (xinv * xinv))) := by rw [mul_assoc, mul_assoc]
                _ = x * (x * ((x * xinv) * xinv)) := by rw [← mul_assoc x xinv]
                _ = x * (x * (1 * xinv)) := by rw [hxinv]
                _ = x * (x * xinv) := by rw [one_mul]
                _ = x * 1 := by rw [hxinv]
                _ = x := mul_one x
      have htcube : t * t * t = zinv * y := by
        calc t * t * t = (zinv * x) * (y * xinv) := by rw [htsq]
          _ = zinv * (x * (y * xinv)) := mul_assoc _ _ _
          _ = zinv * ((x * xinv) * y) := by
              rw [mul_comm y xinv, ← mul_assoc x]
          _ = zinv * (1 * y) := by rw [hxinv]
          _ = zinv * y := by rw [one_mul]
      refine ⟨some t, zinv, z, by rw [mul_comm, hzinv], htsq, htcube, ?_⟩
      change (1 : k) = zinv * z
      rw [mul_comm, hzinv]

private theorem nuCusp_inj (h10 : (1 : k) ≠ 0)
    (hfield : ∀ x : k, x = 0 ∨ ∃ y : k, x * y = 1)
    (q₁ q₂ : Option k) (heq : Proj2Eq (nuCusp q₁) (nuCusp q₂)) :
    q₁ = q₂ := by
  have hdom := field_no_zero_divisors hfield
  rcases heq with ⟨u, v, huv, h1, h2, h3⟩
  cases q₁ with
  | none =>
      cases q₂ with
      | none => rfl
      | some t₂ =>
          change (1 : k) = u * 0 at h3
          rw [mul_zero] at h3
          exact absurd h3 h10
  | some t₁ =>
      cases q₂ with
      | none =>
          change (0 : k) = u * 1 at h3
          rw [mul_one] at h3
          have : (1 : k) = 0 := by rw [← huv, ← h3, zero_mul]
          exact absurd this h10
      | some t₂ =>
          change (1 : k) = u * 1 at h3
          rw [mul_one] at h3
          have hu1 : u = 1 := h3.symm
          subst hu1
          change t₂ * t₂ = 1 * (t₁ * t₁) at h1
          change t₂ * t₂ * t₂ = 1 * (t₁ * t₁ * t₁) at h2
          rw [one_mul] at h1 h2
          congr 1
          rcases hfield t₁ with rfl | ⟨t₁inv, ht₁inv⟩
          · rw [zero_mul] at h1
            rcases hdom t₂ t₂ h1 with h | h <;> exact h.symm
          · calc t₁ = t₁ * 1 := (mul_one t₁).symm
              _ = t₁ * ((t₁ * t₁inv) * (t₁ * t₁inv)) := by congr 1; rw [ht₁inv, mul_one]
              _ = (t₁ * t₁ * t₁) * (t₁inv * t₁inv) := by
                  calc t₁ * ((t₁ * t₁inv) * (t₁ * t₁inv))
                      = t₁ * (t₁ * (t₁inv * (t₁ * t₁inv))) := by rw [mul_assoc t₁]
                    _ = t₁ * (t₁ * ((t₁inv * t₁) * t₁inv)) := by rw [← mul_assoc t₁inv]
                    _ = t₁ * (t₁ * ((t₁ * t₁inv) * t₁inv)) := by rw [mul_comm t₁inv t₁]
                    _ = t₁ * (t₁ * (t₁ * (t₁inv * t₁inv))) := by rw [mul_assoc t₁ t₁inv]
                    _ = (t₁ * t₁ * t₁) * (t₁inv * t₁inv) := by rw [← mul_assoc, ← mul_assoc]
              _ = (t₂ * t₂ * t₂) * (t₁inv * t₁inv) := by rw [← h2]
              _ = (t₂ * t₂) * (t₂ * (t₁inv * t₁inv)) := mul_assoc _ _ _
              _ = (t₁ * t₁) * (t₂ * (t₁inv * t₁inv)) := by rw [h1]
              _ = t₂ * ((t₁ * t₁) * (t₁inv * t₁inv)) := by
                  calc (t₁ * t₁) * (t₂ * (t₁inv * t₁inv))
                      = ((t₁ * t₁) * t₂) * (t₁inv * t₁inv) := (mul_assoc _ _ _).symm
                    _ = (t₂ * (t₁ * t₁)) * (t₁inv * t₁inv) := by rw [mul_comm (t₁ * t₁) t₂]
                    _ = t₂ * ((t₁ * t₁) * (t₁inv * t₁inv)) := mul_assoc _ _ _
              _ = t₂ * 1 := by
                  congr 1
                  calc (t₁ * t₁) * (t₁inv * t₁inv)
                      = t₁ * (t₁ * (t₁inv * t₁inv)) := mul_assoc _ _ _
                    _ = t₁ * ((t₁ * t₁inv) * t₁inv) := by rw [← mul_assoc t₁ t₁inv]
                    _ = t₁ * (1 * t₁inv) := by rw [ht₁inv]
                    _ = t₁ * t₁inv := by rw [one_mul]
                    _ = 1 := ht₁inv
              _ = t₂ := mul_one t₂

-- ============================================================================
-- Section 2: Laurent Ring, Subring A_cusp = k[t^2, t^3], and Integral Domain Proof
-- ============================================================================

private theorem lCoeff_lAdd (f g : RawLaurent k) (m : Int) :
    lCoeff (lAdd f g) m = lCoeff f m + lCoeff g m := by
  induction f with
  | nil => simp only [lAdd, List.nil_append, lCoeff, zero_add]
  | cons t rest ih =>
      change (if t.1 = m then t.2 else 0) + lCoeff (lAdd rest g) m =
        ((if t.1 = m then t.2 else 0) + lCoeff rest m) + lCoeff g m
      rw [ih, add_assoc]

private theorem neg_add_comm_ring (a b : k) : -(a + b) = -a + -b := by
  have hsum : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b) = a + (b + (-a + -b)) := add_assoc _ _ _
      _ = a + ((b + -a) + -b) := by rw [← add_assoc b]
      _ = a + ((-a + b) + -b) := by rw [add_comm b (-a)]
      _ = a + (-a + (b + -b)) := by rw [add_assoc (-a)]
      _ = a + (-a + 0) := by rw [add_neg_cancel b]
      _ = a + -a := by rw [add_zero]
      _ = 0 := add_neg_cancel a
  calc -(a + b) = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + (-a + -b)) := by rw [hsum]
    _ = (-(a + b) + (a + b)) + (-a + -b) := (add_assoc _ _ _).symm
    _ = 0 + (-a + -b) := by rw [neg_add_cancel]
    _ = -a + -b := zero_add _

private theorem lCoeff_lNeg (f : RawLaurent k) (m : Int) :
    lCoeff (lNeg f) m = -lCoeff f m := by
  induction f with
  | nil => simp only [lNeg, List.map_nil, lCoeff, neg_zero]
  | cons t rest ih =>
      change (if t.1 = m then -t.2 else 0) + lCoeff (lNeg rest) m =
        -((if t.1 = m then t.2 else 0) + lCoeff rest m)
      rw [ih, neg_add_comm_ring]
      congr 1
      by_cases h : t.1 = m
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, neg_zero]

private theorem lCoeff_lMul_cons (t : Int × k) (rest g : RawLaurent k) (m : Int) :
    lCoeff (lMul (t :: rest) g) m =
      lCoeff (g.map fun t₂ => (t.1 + t₂.1, t.2 * t₂.2)) m + lCoeff (lMul rest g) m := by
  unfold lMul
  rw [List.flatMap_cons]
  exact lCoeff_lAdd _ _ m

private theorem lCoeff_map_shift (t : Int × k) (g : RawLaurent k) (m : Int) :
    lCoeff (g.map fun t₂ => (t.1 + t₂.1, t.2 * t₂.2)) m = t.2 * lCoeff g (m - t.1) := by
  induction g with
  | nil => simp only [List.map_nil, lCoeff, mul_zero]
  | cons t₂ rest ih =>
      change (if t.1 + t₂.1 = m then t.2 * t₂.2 else 0) +
          lCoeff (rest.map fun s => (t.1 + s.1, t.2 * s.2)) m =
        t.2 * ((if t₂.1 = m - t.1 then t₂.2 else 0) + lCoeff rest (m - t.1))
      rw [ih, mul_add]
      congr 1
      by_cases h : t.1 + t₂.1 = m
      · have h' : t₂.1 = m - t.1 := by omega
        rw [if_pos h, if_pos h']
      · have h' : t₂.1 ≠ m - t.1 := by omega
        rw [if_neg h, if_neg h', mul_zero]

private theorem lMul_congr_right {f g₁ g₂ : RawLaurent k} (hg : LEq g₁ g₂) :
    LEq (lMul f g₁) (lMul f g₂) := by
  intro m
  induction f with
  | nil => rfl
  | cons t rest ih =>
      rw [lCoeff_lMul_cons, lCoeff_lMul_cons, lCoeff_map_shift, lCoeff_map_shift, hg, ih]

private theorem lMul_comm (f g : RawLaurent k) : LEq (lMul f g) (lMul g f) := by
  intro m
  induction f with
  | nil =>
      change 0 = lCoeff (lMul g []) m
      induction g with
      | nil => rfl
      | cons t rest ihg =>
          rw [lCoeff_lMul_cons, lCoeff_map_shift, ← ihg]
          change 0 = t.2 * 0 + 0
          rw [mul_zero, add_zero]
  | cons t₁ rest₁ ih₁ =>
      rw [lCoeff_lMul_cons, lCoeff_map_shift, ih₁]
      clear ih₁
      induction g with
      | nil => simp only [lCoeff, mul_zero, lMul, List.flatMap_nil, add_zero]
      | cons t₂ rest₂ ih₂ =>
          rw [lCoeff_lMul_cons, lCoeff_lMul_cons, List.map_cons]
          change t₁.2 * ((if t₂.1 = m - t₁.1 then t₂.2 else 0) + lCoeff rest₂ (m - t₁.1)) +
              (lCoeff (List.map (fun s => (t₂.1 + s.1, t₂.2 * s.2)) rest₁) m +
               lCoeff (lMul rest₂ rest₁) m) =
            ((if t₂.1 + t₁.1 = m then t₂.2 * t₁.2 else 0) +
              lCoeff (List.map (fun s => (t₂.1 + s.1, t₂.2 * s.2)) rest₁) m) +
              lCoeff (lMul rest₂ (t₁ :: rest₁)) m
          rw [mul_add, ← ih₂]
          have hterm : t₁.2 * (if t₂.1 = m - t₁.1 then t₂.2 else 0) =
              if t₂.1 + t₁.1 = m then t₂.2 * t₁.2 else 0 := by
            by_cases h : t₂.1 = m - t₁.1
            · have h' : t₂.1 + t₁.1 = m := by omega
              rw [if_pos h, if_pos h', mul_comm]
            · have h' : t₂.1 + t₁.1 ≠ m := by omega
              rw [if_neg h, if_neg h', mul_zero]
          rw [hterm]
          have hrearr : ∀ a b c d : k, (a + b) + (c + d) = (a + c) + (b + d) := by
            intro a b c d
            calc (a + b) + (c + d) = a + (b + (c + d)) := add_assoc _ _ _
              _ = a + ((b + c) + d) := by rw [add_assoc b c d]
              _ = a + ((c + b) + d) := by rw [add_comm b c]
              _ = a + (c + (b + d)) := by rw [add_assoc c b d]
              _ = (a + c) + (b + d) := (add_assoc _ _ _).symm
          exact hrearr _ _ _ _

private theorem lMul_congr_left {f₁ f₂ g : RawLaurent k} (hf : LEq f₁ f₂) :
    LEq (lMul f₁ g) (lMul f₂ g) := by
  intro m
  rw [lMul_comm f₁ g m, lMul_comm f₂ g m]
  exact lMul_congr_right hf m

private theorem lCoeff_monomial_self (c : k) (d : Int) :
    lCoeff (lMonomial c d) d = c := by
  unfold lMonomial
  change (if d = d then c else 0) + 0 = c
  rw [if_pos rfl, add_zero]

private theorem lCoeff_monomial_ne (c : k) (d m : Int) (hne : d ≠ m) :
    lCoeff (lMonomial c d) m = 0 := by
  unfold lMonomial
  change (if d = m then c else 0) + 0 = 0
  rw [if_neg hne, add_zero]

-- Support-list canonization (pure constructive)

private def listMax (a : Int) : List Int → Int
  | [] => a
  | x :: xs => listMax (if a ≤ x then x else a) xs

private def dedupInt : List Int → List Int
  | [] => []
  | x :: xs => x :: (dedupInt xs).filter (fun y => decide (y ≠ x))

private theorem mem_dedupInt_iff (l : List Int) (z : Int) : z ∈ dedupInt l ↔ z ∈ l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      unfold dedupInt
      constructor
      · intro h
        cases h with
        | head => exact List.Mem.head xs
        | tail _ hmem =>
            have h' := List.mem_filter.mp hmem
            exact List.Mem.tail x (ih.mp h'.1)
      · intro h
        cases h with
        | head => exact List.Mem.head _
        | tail _ hmem =>
            by_cases hzx : z = x
            · subst hzx; exact List.Mem.head _
            · exact List.Mem.tail x (List.mem_filter.mpr ⟨ih.mpr hmem, by simp only [ne_eq, hzx, not_false_eq_true, decide_true]⟩)

private theorem dedupInt_nodup_head (x : Int) (xs : List Int) :
    x ∉ (dedupInt xs).filter (fun y => decide (y ≠ x)) := by
  intro h
  rw [List.mem_filter] at h
  simp only [ne_eq, not_true_eq_false, decide_false] at h
  exact Bool.false_ne_true h.2

private theorem listMax_ge_init (a : Int) (l : List Int) : a ≤ listMax a l := by
  induction l generalizing a with
  | nil => exact Int.le_refl a
  | cons x xs ih =>
      unfold listMax
      have h1 : a ≤ if a ≤ x then x else a := by split <;> omega
      exact Int.le_trans h1 (ih _)

private theorem listMax_ge_mem (a : Int) (l : List Int) (y : Int) (hy : y ∈ l) :
    y ≤ listMax a l := by
  induction l generalizing a with
  | nil => cases hy
  | cons x xs ih =>
      unfold listMax
      rcases List.mem_cons.mp hy with rfl | hmem
      · have h1 : y ≤ if a ≤ y then y else a := by split <;> omega
        exact Int.le_trans h1 (listMax_ge_init _ xs)
      · exact ih _ hmem

private theorem listMax_mem (a : Int) (l : List Int) : listMax a l ∈ a :: l := by
  induction l generalizing a with
  | nil => exact List.Mem.head []
  | cons x xs ih =>
      unfold listMax
      split
      · rcases List.mem_cons.mp (ih x) with heq | hm
        · rw [heq]; exact List.mem_cons_of_mem a List.mem_cons_self
        · exact List.mem_cons_of_mem a (List.mem_cons_of_mem x hm)
      · rcases List.mem_cons.mp (ih a) with heq | hm
        · rw [heq]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (List.mem_cons_of_mem x hm)

private theorem filter_ne_length_lt (l : List Int) (m : Int) (hm : m ∈ l) :
    (l.filter fun x => decide (x ≠ m)).length < l.length := by
  induction l with
  | nil => cases hm
  | cons x xs ih =>
      rcases List.mem_cons.mp hm with rfl | hmem
      · rw [List.filter_cons]
        have hd : decide (m ≠ m) = false := decide_eq_false (fun h => h rfl)
        rw [hd, if_neg Bool.false_ne_true]
        have hle := List.length_filter_le (fun y => decide (y ≠ m)) xs
        rw [List.length_cons]
        omega
      · have hlt := ih hmem
        rw [List.filter_cons, List.length_cons]
        by_cases hxm : x = m
        · have hd : decide (x ≠ m) = false := decide_eq_false (fun h => h hxm)
          rw [hd, if_neg Bool.false_ne_true]; omega
        · have hd : decide (x ≠ m) = true := decide_eq_true hxm
          rw [hd, if_pos rfl, List.length_cons]; omega

private theorem lCoeff_eq_zero_of_not_mem_fst (f : RawLaurent k) (m : Int)
    (hm : m ∉ f.map Prod.fst) : lCoeff f m = 0 := by
  induction f with
  | nil => rfl
  | cons t rest ih =>
      have hne : t.1 ≠ m := fun heq => hm (heq ▸ List.Mem.head _)
      have hrest : m ∉ rest.map Prod.fst := fun h => hm (List.Mem.tail _ h)
      change (if t.1 = m then t.2 else 0) + lCoeff rest m = 0
      rw [if_neg hne, ih hrest, add_zero]

private theorem lCoeff_map_nodup_eq (S : List Int) (f : RawLaurent k)
    (hnodup : ∀ (a : Int) (l₁ l₂ : List Int), S = l₁ ++ a :: l₂ → a ∉ l₂)
    (m : Int) :
    lCoeff (S.map fun d => (d, lCoeff f d)) m = if m ∈ S then lCoeff f m else 0 := by
  induction S with
  | nil => simp only [List.map_nil, lCoeff, List.not_mem_nil, if_false]
  | cons x xs ih =>
      have hxn : x ∉ xs := hnodup x [] xs rfl
      have hxs : ∀ (a : Int) (l₁ l₂ : List Int), xs = l₁ ++ a :: l₂ → a ∉ l₂ := by
        intro a l₁ l₂ heq
        exact hnodup a (x :: l₁) l₂ (by rw [heq]; rfl)
      rw [List.map_cons]
      change (if x = m then lCoeff f x else 0) + lCoeff (xs.map fun d => (d, lCoeff f d)) m =
        if m ∈ x :: xs then lCoeff f m else 0
      rw [ih hxs]
      by_cases hxm : x = m
      · subst hxm
        rw [if_pos rfl, if_neg hxn, add_zero, if_pos List.mem_cons_self]
      · rw [if_neg hxm, zero_add]
        by_cases hmem : m ∈ xs
        · rw [if_pos hmem, if_pos (List.mem_cons_of_mem x hmem)]
        · have hnot : m ∉ x :: xs := by
            intro hm; cases hm with
            | head => exact hxm rfl
            | tail _ h' => exact hmem h'
          rw [if_neg hmem, if_neg hnot]

private theorem dedupInt_nodup (S : List Int) :
    ∀ (a : Int) (l₁ l₂ : List Int), dedupInt S = l₁ ++ a :: l₂ → a ∉ l₂ := by
  induction S with
  | nil =>
      intro a l₁ l₂ h
      cases l₁ <;> cases h
  | cons x xs ih =>
      intro a l₁ l₂ h
      unfold dedupInt at h
      cases l₁ with
      | nil =>
          injection h with hax htail
          subst hax htail
          exact dedupInt_nodup_head x xs
      | cons y ys =>
          injection h with hxy htail
          intro ha
          have hsub : ∀ (l : List Int) (p : Int → Bool) (u v : List Int),
              l.filter p = u ++ a :: v → a ∈ v →
              ∃ u' v' : List Int, l = u' ++ a :: v' ∧ a ∈ v' := by
            intro l p
            induction l with
            | nil =>
                intro u v hf
                simp only [List.filter_nil] at hf
                cases u <;> cases hf
            | cons z zs ihz =>
                intro u v hf hav
                simp only [List.filter_cons] at hf
                cases hpz : p z with
                | false =>
                    rw [hpz] at hf
                    rcases ihz u v hf hav with ⟨u', v', heq, hm⟩
                    exact ⟨z :: u', v', by rw [heq]; rfl, hm⟩
                | true =>
                    rw [hpz] at hf
                    cases u with
                    | nil =>
                        injection hf with hza hfv
                        subst hza
                        have hm : z ∈ zs := (List.mem_filter.mp (hfv ▸ hav)).1
                        exact ⟨[], zs, rfl, hm⟩
                    | cons w ws =>
                        injection hf with hzw hfv
                        rcases ihz ws v hfv hav with ⟨u', v', heq, hm⟩
                        exact ⟨z :: u', v', by rw [heq]; rfl, hm⟩
          rcases hsub (dedupInt xs) (fun z => decide (z ≠ x)) ys l₂ htail ha with ⟨u', v', heq, hm⟩
          exact ih a u' v' heq hm

private theorem canonize_leq (S : List Int) (f : RawLaurent k)
    (hsupp : ∀ m : Int, m ∉ S → lCoeff f m = 0) :
    LEq f ((dedupInt S).map fun d => (d, lCoeff f d)) := by
  intro m
  rw [lCoeff_map_nodup_eq (dedupInt S) f (dedupInt_nodup S) m]
  by_cases hm : m ∈ S
  · rw [if_pos ((mem_dedupInt_iff S m).mpr hm)]
  · rw [if_neg (fun h => hm ((mem_dedupInt_iff S m).mp h)), hsupp m hm]

private theorem lCoeff_lMul_max (S : List Int) (f g : RawLaurent k) (M₁ M₂ : Int)
    (hsupp : ∀ m : Int, m ∉ S → lCoeff f m = 0)
    (hS : ∀ m : Int, m ∈ S → m ≤ M₁)
    (hg : ∀ j : Int, M₂ < j → lCoeff g j = 0) :
    lCoeff (lMul f g) (M₁ + M₂) = lCoeff f M₁ * lCoeff g M₂ := by
  have hcan := canonize_leq S f hsupp
  rw [lMul_congr_left hcan (M₁ + M₂)]
  have haux : ∀ L : List Int, (∀ m : Int, m ∈ L → m ≤ M₁) →
      lCoeff (lMul (L.map fun d => (d, lCoeff f d)) g) (M₁ + M₂) =
        lCoeff (L.map fun d => (d, lCoeff f d)) M₁ * lCoeff g M₂ := by
    intro L hL
    induction L with
    | nil => simp only [List.map_nil, lMul, List.flatMap_nil, lCoeff, zero_mul]
    | cons d ds ih =>
        rw [List.map_cons, lCoeff_lMul_cons, lCoeff_map_shift,
            ih (fun m hm => hL m (List.Mem.tail d hm))]
        change lCoeff f d * lCoeff g (M₁ + M₂ - d) +
            lCoeff (ds.map fun x => (x, lCoeff f x)) M₁ * lCoeff g M₂ =
          ((if d = M₁ then lCoeff f d else 0) +
            lCoeff (ds.map fun x => (x, lCoeff f x)) M₁) * lCoeff g M₂
        rw [add_mul]
        congr 1
        have hdle : d ≤ M₁ := hL d (List.Mem.head ds)
        by_cases hdeq : d = M₁
        · subst hdeq
          rw [if_pos rfl]
          have hsub : d + M₂ - d = M₂ := by omega
          rw [hsub]
        · rw [if_neg hdeq, zero_mul]
          have hgt : M₂ < M₁ + M₂ - d := by omega
          rw [hg _ hgt, mul_zero]
  rw [haux (dedupInt S) (fun m hm => hS m ((mem_dedupInt_iff S m).mp hm)), ← hcan M₁]

-- Closure of A_cusp = k[t^2, t^3] under multiplication (and +, -, 1)

private theorem isRegU0_lMul {f g : RawLaurent k} (hf : IsRegU0 f) (hg : IsRegU0 g) :
    IsRegU0 (lMul f g) := by
  intro m hm
  let S := (f.map Prod.fst).filter fun d => decide (0 ≤ d)
  have hsupp : ∀ d : Int, d ∉ S → lCoeff f d = 0 := by
    intro d hd
    by_cases hneg : d < 0
    · exact hf d hneg
    · apply lCoeff_eq_zero_of_not_mem_fst f d
      intro hmem
      exact hd (List.mem_filter.mpr ⟨hmem, decide_eq_true (by omega)⟩)
  have hcan := canonize_leq S f hsupp
  rw [lMul_congr_left hcan m]
  have haux : ∀ L : List Int, (∀ d : Int, d ∈ L → 0 ≤ d) →
      lCoeff (lMul (L.map fun d => (d, lCoeff f d)) g) m = 0 := by
    intro L hL
    induction L with
    | nil => rfl
    | cons d ds ih =>
        rw [List.map_cons, lCoeff_lMul_cons, lCoeff_map_shift,
            ih (fun x hx => hL x (List.Mem.tail d hx)), add_zero]
        have hd0 : 0 ≤ d := hL d (List.Mem.head ds)
        rw [hg (m - d) (by omega), mul_zero]
  exact haux (dedupInt S) (fun d hd => of_decide_eq_true (List.mem_filter.mp ((mem_dedupInt_iff S d).mp hd)).2)

private theorem isRegCuspU0_lMul {f g : RawLaurent k}
    (hf : IsRegCuspU0 f) (hg : IsRegCuspU0 g) :
    IsRegCuspU0 (lMul f g) := by
  refine ⟨isRegU0_lMul hf.1 hg.1, ?_⟩
  let S := (f.map Prod.fst).filter fun d => decide (0 ≤ d)
  have hsupp : ∀ d : Int, d ∉ S → lCoeff f d = 0 := by
    intro d hd
    by_cases hneg : d < 0
    · exact hf.1 d hneg
    · apply lCoeff_eq_zero_of_not_mem_fst f d
      intro hmem
      exact hd (List.mem_filter.mpr ⟨hmem, decide_eq_true (by omega)⟩)
  have hcan := canonize_leq S f hsupp
  rw [lMul_congr_left hcan 1]
  have haux : ∀ L : List Int, (∀ d : Int, d ∈ L → 0 ≤ d) →
      lCoeff (lMul (L.map fun d => (d, lCoeff f d)) g) 1 = 0 := by
    intro L hL
    induction L with
    | nil => rfl
    | cons d ds ih =>
        rw [List.map_cons, lCoeff_lMul_cons, lCoeff_map_shift,
            ih (fun x hx => hL x (List.Mem.tail d hx)), add_zero]
        have hd0 : 0 ≤ d := hL d (List.Mem.head ds)
        by_cases h0 : d = 0
        · subst h0
          have hsub : (1 : Int) - 0 = 1 := rfl
          rw [hsub, hg.2, mul_zero]
        · by_cases h1 : d = 1
          · subst h1
            rw [hf.2, zero_mul]
          · rw [hg.1 (1 - d) (by omega), mul_zero]
  exact haux (dedupInt S) (fun d hd => of_decide_eq_true (List.mem_filter.mp ((mem_dedupInt_iff S d).mp hd)).2)

private theorem laurent_integral_domain_aux
    (hdom : ∀ a b : k, a * b = 0 → a = 0 ∨ b = 0)
    (f g : RawLaurent k) (hfg : LEq (lMul f g) []) :
    ∀ (n : Nat) (S T : List Int), S.length + T.length ≤ n →
      (∀ m : Int, m ∉ S → lCoeff f m = 0) →
      (∀ j : Int, j ∉ T → lCoeff g j = 0) →
      LEq f [] ∨ LEq g [] := by
  intro n
  induction n with
  | zero =>
      intro S T hlen hS _
      left
      cases S with
      | nil => exact fun m => hS m List.not_mem_nil
      | cons _ _ => simp only [List.length_cons] at hlen; omega
  | succ n ih =>
      intro S T hlen hS hT
      cases S with
      | nil => left; exact fun m => hS m List.not_mem_nil
      | cons s₀ ss =>
          cases T with
          | nil => right; exact fun j => hT j List.not_mem_nil
          | cons t₀ ts =>
              let S' := s₀ :: ss
              let T' := t₀ :: ts
              let M₁ := listMax s₀ ss
              let M₂ := listMax t₀ ts
              have hS'_len : S'.length = (s₀ :: ss).length := rfl
              have hT'_len : T'.length = (t₀ :: ts).length := rfl
              have hM₁_mem : M₁ ∈ S' := listMax_mem s₀ ss
              have hM₂_mem : M₂ ∈ T' := listMax_mem t₀ ts
              have hS_max : ∀ m : Int, m ∈ S' → m ≤ M₁ := by
                intro m hm
                rcases List.mem_cons.mp hm with heq | hmem
                · rw [heq]; exact listMax_ge_init s₀ ss
                · exact listMax_ge_mem s₀ ss m hmem
              have hT_max : ∀ j : Int, j ∈ T' → j ≤ M₂ := by
                intro j hj
                rcases List.mem_cons.mp hj with heq | hmem
                · rw [heq]; exact listMax_ge_init t₀ ts
                · exact listMax_ge_mem t₀ ts j hmem
              have hg_gt : ∀ j : Int, M₂ < j → lCoeff g j = 0 := by
                intro j hj
                apply hT j
                intro hm
                have := hT_max j hm
                omega
              have hmul0 : lCoeff f M₁ * lCoeff g M₂ = 0 := by
                rw [← lCoeff_lMul_max S' f g M₁ M₂ hS hS_max hg_gt]
                exact hfg (M₁ + M₂)
              rcases hdom _ _ hmul0 with hf0 | hg0
              · let S'' := S'.filter fun x => decide (x ≠ M₁)
                have hlt : S''.length < S'.length := filter_ne_length_lt S' M₁ hM₁_mem
                apply ih S'' T' (by omega)
                · intro m hm
                  by_cases hmeq : m = M₁
                  · subst hmeq; exact hf0
                  · apply hS m
                    intro hmem
                    exact hm (List.mem_filter.mpr ⟨hmem, decide_eq_true hmeq⟩)
                · exact hT
              · let T'' := T'.filter fun x => decide (x ≠ M₂)
                have hlt : T''.length < T'.length := filter_ne_length_lt T' M₂ hM₂_mem
                apply ih S' T'' (by omega) hS
                · intro j hj
                  by_cases hjeq : j = M₂
                  · subst hjeq; exact hg0
                  · apply hT j
                    intro hmem
                    exact hj (List.mem_filter.mpr ⟨hmem, decide_eq_true hjeq⟩)

private theorem laurent_integral_domain
    (hdom : ∀ a b : k, a * b = 0 → a = 0 ∨ b = 0)
    (f g : RawLaurent k) (hfg : LEq (lMul f g) []) :
    LEq f [] ∨ LEq g [] :=
  laurent_integral_domain_aux hdom f g hfg
    ((f.map Prod.fst).length + (g.map Prod.fst).length)
    (f.map Prod.fst) (g.map Prod.fst) (Nat.le_refl _)
    (lCoeff_eq_zero_of_not_mem_fst f) (lCoeff_eq_zero_of_not_mem_fst g)

-- ============================================================================
-- Section 3: Cech H^0, H^1 of P^1 and C_cusp (Part 2)
-- ============================================================================

private theorem lCoeff_filter (h : RawLaurent k) (p : Int → Bool) (m : Int) :
    lCoeff (h.filter fun t => p t.1) m = if p m then lCoeff h m else 0 := by
  induction h with
  | nil => simp only [List.filter_nil, lCoeff, ite_self]
  | cons t rest ih =>
      rw [List.filter_cons]
      cases hpt : p t.1 with
      | false =>
          rw [if_neg Bool.false_ne_true, ih]
          by_cases htm : t.1 = m
          · subst htm
            simp only [hpt, Bool.false_eq_true, ↓reduceIte]
          · change (if p m then lCoeff rest m else 0) =
              if p m then (if t.1 = m then t.2 else 0) + lCoeff rest m else 0
            rw [if_neg htm, zero_add]
      | true =>
          rw [if_pos rfl]
          change (if t.1 = m then t.2 else 0) + lCoeff (rest.filter fun s => p s.1) m =
            if p m then (if t.1 = m then t.2 else 0) + lCoeff rest m else 0
          rw [ih]
          by_cases htm : t.1 = m
          · subst htm
            rw [hpt, if_pos rfl, if_pos rfl, if_pos rfl]
          · rw [if_neg htm, zero_add]
            cases p m with
            | false => rfl
            | true => simp only [↓reduceIte, zero_add]

private theorem part2_cech (h10 : (1 : k) ≠ 0) :
    (∀ f : RawLaurent k, IsRegU0 f → IsRegU1 f → LEq f (lMonomial (lCoeff f 0) 0)) ∧
    (∀ h : RawLaurent k, IsP1Coboundary h) ∧
    (∀ f : RawLaurent k, IsRegCuspU0 f → IsRegU1 f → LEq f (lMonomial (lCoeff f 0) 0)) ∧
    (∀ h : RawLaurent k, IsCuspCoboundary h ↔ lCoeff h 1 = 0) ∧
    (∀ c : k, lCoeff (lMonomial c 1) 1 = c) ∧
    ¬ IsCuspCoboundary (lMonomial (1 : k) 1) := by
  have hH0 : ∀ f : RawLaurent k, IsRegU0 f → IsRegU1 f → LEq f (lMonomial (lCoeff f 0) 0) := by
    intro f hf0 hf1 m
    by_cases hm0 : m = 0
    · subst hm0; rw [lCoeff_monomial_self]
    · rw [lCoeff_monomial_ne _ 0 m (Ne.symm hm0)]
      by_cases hneg : m < 0
      · exact hf0 m hneg
      · exact hf1 m (by omega)
  have hCusp : ∀ h : RawLaurent k, IsCuspCoboundary h ↔ lCoeff h 1 = 0 := by
    intro h
    constructor
    · rintro ⟨f₀, f₁, hf₀, hf₁, heq⟩
      rw [heq 1, lCoeff_lAdd, hf₀.2, hf₁ 1 (by omega), add_zero]
    · intro h1
      let f₀ := h.filter fun t => decide (0 ≤ t.1 ∧ t.1 ≠ 1)
      let f₁ := h.filter fun t => decide (t.1 < 0)
      refine ⟨f₀, f₁, ⟨?_, ?_⟩, ?_, ?_⟩
      · intro m hm
        rw [lCoeff_filter h (fun d => decide (0 ≤ d ∧ d ≠ 1)) m]
        have hd : decide (0 ≤ m ∧ m ≠ 1) = false := decide_eq_false (by omega)
        rw [hd]; rfl
      · rw [lCoeff_filter h (fun d => decide (0 ≤ d ∧ d ≠ 1)) 1]
        have hd : decide ((0 : Int) ≤ 1 ∧ (1 : Int) ≠ 1) = false := decide_eq_false (by omega)
        rw [hd]; rfl
      · intro m hm
        rw [lCoeff_filter h (fun d => decide (d < 0)) m]
        have hd : decide (m < 0) = false := decide_eq_false (by omega)
        rw [hd]; rfl
      · intro m
        rw [lCoeff_lAdd, lCoeff_filter h (fun d => decide (0 ≤ d ∧ d ≠ 1)) m,
            lCoeff_filter h (fun d => decide (d < 0)) m]
        by_cases hneg : m < 0
        · have hd0 : decide (0 ≤ m ∧ m ≠ 1) = false := decide_eq_false (by omega)
          have hd1 : decide (m < 0) = true := decide_eq_true hneg
          rw [hd0, hd1]; change lCoeff h m = 0 + lCoeff h m; rw [zero_add]
        · by_cases hm1 : m = 1
          · subst hm1
            have hd0 : decide ((0 : Int) ≤ 1 ∧ (1 : Int) ≠ 1) = false := decide_eq_false (by omega)
            have hd1 : decide ((1 : Int) < 0) = false := decide_eq_false (by omega)
            rw [hd0, hd1]; change lCoeff h 1 = 0 + 0; rw [h1, add_zero]
          · have hd0 : decide (0 ≤ m ∧ m ≠ 1) = true := decide_eq_true (by omega)
            have hd1 : decide (m < 0) = false := decide_eq_false (by omega)
            rw [hd0, hd1]; change lCoeff h m = lCoeff h m + 0; rw [add_zero]
  refine ⟨hH0, ?_, fun f hf => hH0 f hf.1, hCusp, fun c => lCoeff_monomial_self c 1, ?_⟩
  · intro h
    let f₀ := h.filter fun t => decide (0 ≤ t.1)
    let f₁ := h.filter fun t => decide (t.1 < 0)
    refine ⟨f₀, f₁, ?_, ?_, ?_⟩
    · intro m hm
      rw [lCoeff_filter h (fun d => decide (0 ≤ d)) m]
      have hd : decide (0 ≤ m) = false := decide_eq_false (by omega)
      rw [hd]; rfl
    · intro m hm
      rw [lCoeff_filter h (fun d => decide (d < 0)) m]
      have hd : decide (m < 0) = false := decide_eq_false (by omega)
      rw [hd]; rfl
    · intro m
      rw [lCoeff_lAdd, lCoeff_filter h (fun d => decide (0 ≤ d)) m,
          lCoeff_filter h (fun d => decide (d < 0)) m]
      by_cases hneg : m < 0
      · have hd0 : decide (0 ≤ m) = false := decide_eq_false (by omega)
        have hd1 : decide (m < 0) = true := decide_eq_true hneg
        rw [hd0, hd1]; change lCoeff h m = 0 + lCoeff h m; rw [zero_add]
      · have hd0 : decide (0 ≤ m) = true := decide_eq_true (by omega)
        have hd1 : decide (m < 0) = false := decide_eq_false (by omega)
        rw [hd0, hd1]; change lCoeff h m = lCoeff h m + 0; rw [add_zero]
  · intro hc
    have h0 := (hCusp (lMonomial (1 : k) 1)).mp hc
    rw [lCoeff_monomial_self] at h0
    exact h10 h0

-- ============================================================================
-- Section 4: Global 1-Forms, Pic^0(C_cusp) = G_a, and Alb(C_cusp) = 0 (Part 3)
-- ============================================================================

private theorem part3_omega_pic_alb (h10 : (1 : k) ≠ 0)
    (hfield : ∀ x : k, x = 0 ∨ ∃ y : k, x * y = 1) :
    (∀ p : RawLaurent k, IsGlobalOneFormP1 p ↔ LEq p []) ∧
    (∀ a b : k, dualMul (gaEmbed a) (gaEmbed b) = gaEmbed (a + b)) ∧
    (∀ a b : k, gaEmbed a = gaEmbed b → a = b) ∧
    (∀ (A : Type) (Φ : (k × k × k) → A),
      (∀ p q, Proj2Eq p q → Φ p = Φ q) →
      (∀ t₁ t₂ : Option k, Φ (nuCusp t₁) = Φ (nuCusp t₂)) →
      ∀ p q : k × k × k, OnCuspidalCubic p → OnCuspidalCubic q → Φ p = Φ q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    constructor
    · intro ⟨h0, h1⟩ m
      by_cases hneg : m < 0
      · exact h0 m hneg
      · have hm' : -(m + 2) < 0 := by omega
        have heq : -(-(m + 2) + 2) = m := by omega
        have hz := h1 (-(m + 2)) hm'
        rw [heq] at hz
        exact hz
    · intro hp0
      exact ⟨fun m _ => hp0 m, fun m _ => hp0 _⟩
  · intro a b
    unfold dualMul gaEmbed
    dsimp only
    rw [mul_one, one_mul, mul_one, add_comm]
  · intro a b hab
    exact congrArg Prod.snd hab
  · intro A Φ hproj hconst p q hp hq
    rcases nuCusp_surj h10 hfield p hp with ⟨t₁, ht₁⟩
    rcases nuCusp_surj h10 hfield q hq with ⟨t₂, ht₂⟩
    rw [hproj p (nuCusp t₁) ht₁, hproj q (nuCusp t₂) ht₂]
    exact hconst t₁ t₂

end FieldSection

-- ============================================================================
-- Section 5: Concrete Field Witness (F_2 = Bool) (Part 4)
-- ============================================================================

private theorem part4_f2_witness :
    ∃ (k : Type) (_ : CommRing k),
      (1 : k) ≠ 0 ∧ (∀ x : k, x = 0 ∨ ∃ y : k, x * y = 1) := by
  let f2Ring : CommRing Bool := {
    add := xor
    add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
    zero := false
    zero_add := fun a => by cases a <;> rfl
    add_zero := fun a => by cases a <;> rfl
    nsmul := fun n a => if n % 2 = 0 then false else a
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun n a => by
      change (if (n + 1) % 2 = 0 then false else a) = xor (if n % 2 = 0 then false else a) a
      by_cases h : n % 2 = 0
      · have h1 : (n + 1) % 2 ≠ 0 := by omega
        rw [if_neg h1, if_pos h]; cases a <;> rfl
      · have h1 : (n + 1) % 2 = 0 := by omega
        rw [if_pos h1, if_neg h]; cases a <;> rfl
    add_comm := fun a b => by cases a <;> cases b <;> rfl
    neg := id
    sub := xor
    sub_eq_add_neg := fun _ _ => rfl
    zsmul := fun z a => if z % 2 = 0 then false else a
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun n a => by
      change (if ((n + 1 : Nat) : Int) % 2 = 0 then false else a) = xor (if (n : Int) % 2 = 0 then false else a) a
      by_cases h : ((n : Int) % 2) = 0
      · have h1 : (((n + 1 : Nat) : Int) % 2) ≠ 0 := by omega
        rw [if_neg h1, if_pos h]; cases a <;> rfl
      · have h1 : (((n + 1 : Nat) : Int) % 2) = 0 := by omega
        rw [if_pos h1, if_neg h]; cases a <;> rfl
    zsmul_neg' := fun n a => by
      change (if (Int.negSucc n) % 2 = 0 then false else a) = (if ((n + 1 : Nat) : Int) % 2 = 0 then false else a)
      by_cases h : (((n + 1 : Nat) : Int) % 2) = 0
      · have h1 : (Int.negSucc n) % 2 = 0 := by omega
        rw [if_pos h1, if_pos h]
      · have h1 : (Int.negSucc n) % 2 ≠ 0 := by omega
        rw [if_neg h1, if_neg h]
    neg_add_cancel := fun a => by cases a <;> rfl
    mul := and
    left_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
    right_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
    zero_mul := fun a => by cases a <;> rfl
    mul_zero := fun a => by cases a <;> rfl
    mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
    one := true
    one_mul := fun a => by cases a <;> rfl
    mul_one := fun a => by cases a <;> rfl
    mul_comm := fun a b => by cases a <;> cases b <;> rfl
    npow := fun n a => if n = 0 then true else a
    npow_zero := fun _ => rfl
    npow_succ := fun n a => by
      cases n with
      | zero => cases a <;> rfl
      | succ m => cases a <;> rfl
  }
  refine ⟨Bool, f2Ring, fun h => Bool.noConfusion h, ?_⟩
  intro x
  cases x with
  | false => left; rfl
  | true => right; exact ⟨true, rfl⟩

-- ============================================================================
-- Section 6: Final Assembly of OMA.solution
-- ============================================================================

private theorem main_proof : type_of% @OMA.S_mo_336630.main := by
  refine ⟨?_, part4_f2_witness⟩
  intro k _ h10 hfield
  have hdom := field_no_zero_divisors hfield
  refine ⟨⟨nuCusp_on_cubic h10, nuCusp_surj h10 hfield, nuCusp_inj h10 hfield, ?_, ?_, ?_⟩,
    part2_cech h10, part3_omega_pic_alb h10 hfield⟩
  · exact ⟨fun m hm => lCoeff_monomial_ne (1 : k) 0 m (by omega),
           lCoeff_monomial_ne (1 : k) 0 1 (by omega)⟩
  · intro f g hf hg
    refine ⟨⟨fun m hm => by rw [lCoeff_lAdd, hf.1 m hm, hg.1 m hm, add_zero],
             by rw [lCoeff_lAdd, hf.2, hg.2, add_zero]⟩,
            ⟨fun m hm => by rw [lCoeff_lNeg, hf.1 m hm, neg_zero],
             by rw [lCoeff_lNeg, hf.2, neg_zero]⟩,
            isRegCuspU0_lMul hf hg⟩
  · intro f g _ _ hfg
    exact laurent_integral_domain hdom f g hfg

end OMA.P_mo_336630

theorem OMA.solution : type_of% @OMA.S_mo_336630.main :=
  OMA.P_mo_336630.main_proof
