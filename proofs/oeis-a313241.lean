import OMAStatements.S_oeis_a313241

namespace OMA.S_oeis_a313241

abbrev V := ℤ × ℤ × Fin 9

def tgetN (T B k : ℕ) : ℕ := T >>> (B * k) % 2 ^ B
def tget (T B off k : ℕ) : ℤ := (tgetN T B k : ℤ) - (off : ℤ)

def CcT (s : ℕ) : ℕ :=
  match s with
  | 0 => 449236627
  | 1 => 483871346
  | 2 => 659142029
  | 3 => 484952657
  | 4 => 624540077
  | 5 => 519554609
  | 6 => 623458766
  | 7 => 554189328
  | 8 => 588824047
  | _ => 0

def Ac (i : Fin 6) : ℤ := tget 520668687 5 16 i.val

def Bc (i : Fin 6) : ℤ := tget 798729449 5 16 i.val

def Cc (s : Fin 9) (i : Fin 6) : ℤ := tget (CcT s.val) 5 16 i.val

def pot (v : V) (i : Fin 6) : ℤ := Ac i * v.1 + Bc i * v.2.1 + Cc v.2.2 i
def F (v : V) : ℤ := max (max (max (max (max (pot v 0) (pot v 1)) (pot v 2)) (pot v 3)) (pot v 4)) (pot v 5)

theorem le_F0 (v : V) : pot v 0 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_refl _)))))
theorem le_F1 (v : V) : pot v 1 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))
theorem le_F2 (v : V) : pot v 2 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
theorem le_F3 (v : V) : pot v 3 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
theorem le_F4 (v : V) : pot v 4 ≤ F v := le_max_of_le_left (le_max_right _ _)
theorem le_F5 (v : V) : pot v 5 ≤ F v := le_max_right _ _

theorem le_F (v : V) (i : Fin 6) : pot v i ≤ F v := by
  fin_cases i
  exacts [le_F0 v, le_F1 v, le_F2 v, le_F3 v, le_F4 v, le_F5 v]

theorem F_le (v : V) (t : ℤ) (h0 : pot v 0 ≤ t) (h1 : pot v 1 ≤ t) (h2 : pot v 2 ≤ t)
    (h3 : pot v 3 ≤ t) (h4 : pot v 4 ≤ t) (h5 : pot v 5 ≤ t) : F v ≤ t :=
  max_le (max_le (max_le (max_le (max_le h0 h1) h2) h3) h4) h5

theorem F_le_all (v : V) (t : ℤ) (h : ∀ i, pot v i ≤ t) : F v ≤ t :=
  F_le v t (h 0) (h 1) (h 2) (h 3) (h 4) (h 5)

theorem max_ex {v : V} {a b : ℤ} (ha : ∃ i, a = pot v i) (hb : ∃ i, b = pot v i) :
    ∃ i, max a b = pot v i := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem exists_F (v : V) : ∃ i, F v = pot v i :=
  max_ex (max_ex (max_ex (max_ex (max_ex ⟨0, rfl⟩ ⟨1, rfl⟩) ⟨2, rfl⟩) ⟨3, rfl⟩) ⟨4, rfl⟩) ⟨5, rfl⟩

def dl (e : Fin 9 × Fin 9 × ℤ × ℤ) (j : Fin 6) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

theorem E_step : ∀ e ∈ E, ∀ j : Fin 6, dl e j ≤ 1 ∧ -dl e j ≤ 1 := by decide +kernel
theorem E_move : ∀ e ∈ E, e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1 := by decide +kernel

theorem adj_of_mem (e : Fin 9 × Fin 9 × ℤ × ℤ) (he : e ∈ E) (x y : ℤ) :
    G.Adj (x, y, e.1) (x + e.2.2.1, y + e.2.2.2, e.2.1) := by
  rw [G, SimpleGraph.fromRel_adj]
  refine ⟨fun h => ?_, Or.inl ⟨e, he, rfl, rfl, rfl, rfl⟩⟩
  simp only [Prod.mk.injEq] at h
  rcases E_move e he with h' | h' | h' <;> omega

theorem shift (x y : ℤ) (e : Fin 9 × Fin 9 × ℤ × ℤ) (j : Fin 6) :
    pot (x + e.2.2.1, y + e.2.2.2, e.2.1) j = pot (x, y, e.1) j + dl e j := by
  simp only [pot, dl]; ring

theorem lip (u w : V) (h : G.Adj u w) : F w ≤ F u + 1 := by
  rw [G, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, ⟨e, he, h1, h2, h3, h4⟩ | ⟨e, he, h1, h2, h3, h4⟩⟩ := h
  · obtain ⟨x, y, s⟩ := u; obtain ⟨x', y', s'⟩ := w
    simp only at h1 h2 h3 h4; subst h1 h2 h3 h4
    refine F_le_all _ _ fun j => ?_
    have := (E_step e he j).1; have := le_F (x, y, e.1) j; rw [shift x y e j]; omega
  · obtain ⟨x, y, s⟩ := w; obtain ⟨x', y', s'⟩ := u
    simp only at h1 h2 h3 h4; subst h1 h2 h3 h4
    refine F_le_all _ _ fun j => ?_
    have := (E_step e he j).2; have hu := le_F (x + e.2.2.1, y + e.2.2.2, e.2.1) j; rw [shift x y e j] at hu; omega

theorem step_down (v w : V) (hadj : G.Adj v w) (h : ∀ j, pot w j ≤ F v - 1) : F w + 1 = F v := by
  have := F_le_all w (F v - 1) h; have := lip w v hadj.symm; omega

def tri (a b c : ℤ × ℤ × ℤ) (s : ℤ) : Bool :=
  let m1 := s * (b.1 * c.2.1 - b.2.1 * c.1)
  let m2 := s * (c.1 * a.2.1 - c.2.1 * a.1)
  let m3 := s * (a.1 * b.2.1 - a.2.1 * b.1)
  decide (0 ≤ m1 ∧ 0 ≤ m2 ∧ 0 ≤ m3 ∧ 0 < m1 * a.2.2 + m2 * b.2.2 + m3 * c.2.2)

theorem tri_contra (x y : ℤ) (a b c : ℤ × ℤ × ℤ) (s : ℤ) (ht : tri a b c s = true)
    (ha : a.1 * x + a.2.1 * y + a.2.2 ≤ 0) (hb : b.1 * x + b.2.1 * y + b.2.2 ≤ 0)
    (hc : c.1 * x + c.2.1 * y + c.2.2 ≤ 0) : False := by
  unfold tri at ht; simp only [decide_eq_true_eq] at ht
  obtain ⟨m1, m2, m3, hp⟩ := ht
  have e1 := mul_nonpos_of_nonneg_of_nonpos m1 ha
  have e2 := mul_nonpos_of_nonneg_of_nonpos m2 hb
  have e3 := mul_nonpos_of_nonneg_of_nonpos m3 hc
  have hid : s * (b.1 * c.2.1 - b.2.1 * c.1) * (a.1 * x + a.2.1 * y + a.2.2) +
      s * (c.1 * a.2.1 - c.2.1 * a.1) * (b.1 * x + b.2.1 * y + b.2.2) +
      s * (a.1 * b.2.1 - a.2.1 * b.1) * (c.1 * x + c.2.1 * y + c.2.2) =
      s * (b.1 * c.2.1 - b.2.1 * c.1) * a.2.2 + s * (c.1 * a.2.1 - c.2.1 * a.1) * b.2.2 +
        s * (a.1 * b.2.1 - a.2.1 * b.1) * c.2.2 := by ring
  linarith

def tri2 (a b c : ℤ × ℤ × ℤ) : Bool := tri a b c 1 || tri a b c (-1)

theorem tri2_contra (x y : ℤ) (a b c : ℤ × ℤ × ℤ) (ht : tri2 a b c = true)
    (ha : a.1 * x + a.2.1 * y + a.2.2 ≤ 0) (hb : b.1 * x + b.2.1 * y + b.2.2 ≤ 0)
    (hc : c.1 * x + c.2.1 * y + c.2.2 ≤ 0) : False := by
  unfold tri2 at ht; simp only [Bool.or_eq_true] at ht
  rcases ht with h | h
  · exact tri_contra x y a b c 1 h ha hb hc
  · exact tri_contra x y a b c (-1) h ha hb hc

def cone4 (a b c d : ℤ × ℤ × ℤ) : Bool :=
  tri2 b c d || tri2 a c d || tri2 a b d || tri2 a b c

theorem cone4_contra (x y : ℤ) (a b c d : ℤ × ℤ × ℤ) (ht : cone4 a b c d = true)
    (ha : a.1 * x + a.2.1 * y + a.2.2 ≤ 0) (hb : b.1 * x + b.2.1 * y + b.2.2 ≤ 0)
    (hc : c.1 * x + c.2.1 * y + c.2.2 ≤ 0) (hd : d.1 * x + d.2.1 * y + d.2.2 ≤ 0) : False := by
  unfold cone4 at ht; simp only [Bool.or_eq_true] at ht
  rcases ht with ((h | h) | h) | h
  · exact tri2_contra x y b c d h hb hc hd
  · exact tri2_contra x y a c d h ha hc hd
  · exact tri2_contra x y a b d h ha hb hd
  · exact tri2_contra x y a b c h ha hb hc

def vec4 (s : Fin 9) (i j : Fin 6) (e1 e2 e3 r : ℤ) : Bool :=
  cone4 (Ac (i - 1) - Ac i, Bc (i - 1) - Bc i, Cc s (i - 1) - Cc s i + e1)
    (Ac (i + 1) - Ac i, Bc (i + 1) - Bc i, Cc s (i + 1) - Cc s i + e2)
    (Ac i - Ac j, Bc i - Bc j, Cc s i - Cc s j + e3)
    (-Ac i, -Bc i, r - Cc s i)

theorem vec4_contra (v : V) (i j : Fin 6) (e1 e2 e3 r : ℤ) (hv : vec4 v.2.2 i j e1 e2 e3 r = true)
    (f1 : pot v (i - 1) ≤ pot v i - e1) (f2 : pot v (i + 1) ≤ pot v i - e2)
    (f3 : pot v i ≤ pot v j - e3) (f0 : r ≤ pot v i) : False := by
  refine cone4_contra v.1 v.2.1 _ _ _ _ hv ?_ ?_ ?_ ?_ <;>
    { simp only [pot, sub_mul, neg_mul] at f1 f2 f3 f0 ⊢; linarith }

def nonadj (i j : Fin 6) : Prop := j ≠ i - 1 ∧ j ≠ i ∧ j ≠ i + 1
instance : DecidableRel nonadj := fun i j => by unfold nonadj; infer_instance

theorem far_ok : ∀ s : Fin 9, ∀ i j : Fin 6, nonadj i j → vec4 s i j 0 0 (-1) 5 = true := by
  decide +kernel

theorem far (s : Fin 9) (i j : Fin 6) (hij : nonadj i j) (x y : ℤ)
    (h : F (x, y, s) = pot (x, y, s) i) (hF : 4 < F (x, y, s)) :
    pot (x, y, s) j ≤ pot (x, y, s) i - 2 := by
  by_contra hc
  exact vec4_contra (x, y, s) i j 0 0 (-1) 5 (far_ok s i j hij)
    (by have := le_F (x, y, s) (i - 1); omega)
    (by have := le_F (x, y, s) (i + 1); omega)
    (by omega) (by omega)

def scl (d : ℤ) : Fin 3 := if 2 ≤ d then 2 else if d = 1 then 1 else 0

theorem scl_le (d : ℤ) (hd : 0 ≤ d) : ((scl d).val : ℤ) ≤ d := by
  have e2 : ((2 : Fin 3).val : ℤ) = 2 := rfl
  have e1 : ((1 : Fin 3).val : ℤ) = 1 := rfl
  have e0 : ((0 : Fin 3).val : ℤ) = 0 := rfl
  unfold scl; split_ifs <;> omega

theorem scl_eq (d : ℤ) (hd : 0 ≤ d) (h1 : (scl d).val ≤ 1) : d = (scl d).val := by
  have e2 : (2 : Fin 3).val = 2 := rfl
  have e1 : (1 : Fin 3).val = 1 := rfl
  have e0 : (0 : Fin 3).val = 0 := rfl
  unfold scl at *; split_ifs at * <;> omega

def cr0 (i : Fin 6) : ℤ :=
  (Ac i - Ac (i + 1)) * (Bc i - Bc (i - 1)) - (Ac i - Ac (i - 1)) * (Bc i - Bc (i + 1))
def crSgn (i : Fin 6) : ℤ := if 0 < cr0 i then 1 else -1
def crU0 (i : Fin 6) : ℤ := crSgn i * cr0 i
def crU1 (i : Fin 6) : ℤ := crSgn i * (Ac i * (Bc i - Bc (i - 1)) - Bc i * (Ac i - Ac (i - 1)))
def crU2 (i : Fin 6) : ℤ := crSgn i * ((Ac i - Ac (i + 1)) * Bc i - (Bc i - Bc (i + 1)) * Ac i)
def gdN (i : Fin 6) : ℤ := Int.gcd (Ac i - Ac (i + 1)) (Bc i - Bc (i + 1))
def gdP (i : Fin 6) : ℤ := Int.gcd (Ac i - Ac (i - 1)) (Bc i - Bc (i - 1))

def ruleOK (s : Fin 9) (i : Fin 6) (c1 c2 : Fin 3) : Bool :=
  (E.any fun e => decide (e.1 = s ∧ dl e i ≤ -1 ∧ dl e (i + 1) ≤ (c1.val : ℤ) - 1 ∧
    dl e (i - 1) ≤ (c2.val : ℤ) - 1)) ||
  decide (c1.val ≤ 1 ∧ ¬ gdN i ∣ (c1.val : ℤ) - (Cc s i - Cc s (i + 1))) ||
  decide (c2.val ≤ 1 ∧ ¬ gdP i ∣ (c2.val : ℤ) - (Cc s i - Cc s (i - 1))) ||
  decide (c1.val ≤ 1 ∧ c2.val ≤ 1 ∧ 0 < crU0 i ∧
    crU1 i * ((c1.val : ℤ) - (Cc s i - Cc s (i + 1))) +
      crU2 i * ((c2.val : ℤ) - (Cc s i - Cc s (i - 1))) + crU0 i * Cc s i ≤ crU0 i * 4)

theorem rule_ok : ∀ s i c1 c2, ruleOK s i c1 c2 = true := by decide +kernel

theorem point_contra (x y : ℤ) (s : Fin 9) (i : Fin 6) (c1 c2 u1 u2 u0 : ℤ) (hu0 : 0 < u0)
    (ha : u1 * (Ac i - Ac (i + 1)) + u2 * (Ac i - Ac (i - 1)) = u0 * Ac i)
    (hb : u1 * (Bc i - Bc (i + 1)) + u2 * (Bc i - Bc (i - 1)) = u0 * Bc i)
    (hc : u1 * (c1 - (Cc s i - Cc s (i + 1))) + u2 * (c2 - (Cc s i - Cc s (i - 1))) + u0 * Cc s i ≤ u0 * 4)
    (e1 : pot (x, y, s) i - pot (x, y, s) (i + 1) = c1)
    (e2 : pot (x, y, s) i - pot (x, y, s) (i - 1) = c2)
    (hF : 4 < pot (x, y, s) i) : False := by
  have m1 : u1 * (pot (x, y, s) i - pot (x, y, s) (i + 1)) = u1 * c1 := by rw [e1]
  have m2 : u2 * (pot (x, y, s) i - pot (x, y, s) (i - 1)) = u2 * c2 := by rw [e2]
  have key := mul_lt_mul_of_pos_left hF hu0
  have ha' : (u1 * (Ac i - Ac (i + 1)) + u2 * (Ac i - Ac (i - 1))) * x = u0 * Ac i * x := by rw [ha]
  have hb' : (u1 * (Bc i - Bc (i + 1)) + u2 * (Bc i - Bc (i - 1))) * y = u0 * Bc i * y := by rw [hb]
  simp only [pot] at m1 m2 key
  nlinarith [ha', hb', m1, m2, key, hc]

theorem dvd_contra (x y a b c g : ℤ) (ha : g ∣ a) (hb : g ∣ b) (hc : ¬ g ∣ c) (e : a * x + b * y = c) :
    False :=
  hc (e ▸ dvd_add (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y))

theorem far_step (s : Fin 9) (i : Fin 6) (x y : ℤ) (h : F (x, y, s) = pot (x, y, s) i)
    (hF : 4 < F (x, y, s)) : ∃ w, G.Adj (x, y, s) w ∧ F w + 1 = F (x, y, s) := by
  have p1 : 0 ≤ pot (x, y, s) i - pot (x, y, s) (i + 1) := by have := le_F (x, y, s) (i + 1); omega
  have p2 : 0 ≤ pot (x, y, s) i - pot (x, y, s) (i - 1) := by have := le_F (x, y, s) (i - 1); omega
  have hv := rule_ok s i (scl (pot (x, y, s) i - pot (x, y, s) (i + 1)))
    (scl (pot (x, y, s) i - pot (x, y, s) (i - 1)))
  have q1 := scl_le _ p1; have q2 := scl_le _ p2
  unfold ruleOK at hv
  simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hv
  rcases hv with ((⟨e, hmem, he1, hdi, hdn, hdp⟩ | ⟨hc1, hg1⟩) | ⟨hc2, hg2⟩) | ⟨hc1, hc2, hu0, hc⟩
  · have ha := adj_of_mem e hmem x y; rw [he1] at ha
    refine ⟨_, ha, step_down _ _ ha fun j => ?_⟩
    have hsh := shift x y e j; rw [he1] at hsh; rw [hsh]
    have hst := (E_step e hmem j).1; have hj := le_F (x, y, s) j
    by_cases hjp : j = i - 1
    · subst hjp; omega
    by_cases hji : j = i
    · subst hji; omega
    by_cases hjn : j = i + 1
    · subst hjn; omega
    have := far s i j ⟨hjp, hji, hjn⟩ x y h hF; omega
  · have e1 := scl_eq _ p1 hc1
    generalize scl (pot (x, y, s) i - pot (x, y, s) (i + 1)) = c at e1 hg1
    simp only [pot] at e1
    exact (dvd_contra x y _ _ _ (gdN i) (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _) hg1 (by linear_combination e1)).elim
  · have e2 := scl_eq _ p2 hc2
    generalize scl (pot (x, y, s) i - pot (x, y, s) (i - 1)) = c at e2 hg2
    simp only [pot] at e2
    exact (dvd_contra x y _ _ _ (gdP i) (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _) hg2 (by linear_combination e2)).elim
  · exact (point_contra x y s i _ _ (crU1 i) (crU2 i) (crU0 i) hu0
      (by unfold crU1 crU2 crU0 cr0; ring) (by unfold crU1 crU2 crU0 cr0; ring)
      hc (scl_eq _ p1 hc1) (scl_eq _ p2 hc2) (h ▸ hF)).elim

theorem far_desc (v : V) (hF : 4 < F v) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v; obtain ⟨i, hi⟩ := exists_F (x, y, s); exact far_step s i x y hi hF

theorem c25_ok : Ac 2 + Ac 5 = 0 ∧ Bc 2 + Bc 5 = 0 ∧ ∀ s : Fin 9, -1 ≤ Cc s 2 + Cc s 5 := by
  decide +kernel

theorem F_nonneg (v : V) : 0 ≤ F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨ha, hb, hc⟩ := c25_ok
  have := le_F (x, y, s) 2; have := le_F (x, y, s) 5; have := hc s
  have : pot (x, y, s) 2 + pot (x, y, s) 5 = Cc s 2 + Cc s 5 := by
    simp only [pot]; linear_combination x * ha + y * hb
  omega

theorem Cbound : ∀ s : Fin 9, ∀ j : Fin 6, -4 ≤ Cc s j ∧ Cc s j ≤ 4 := by decide +kernel

theorem box_pairs : 1 * Ac 2 + 1 * Ac 3 = 2 ∧ 1 * Bc 2 + 1 * Bc 3 = 0 ∧
    1 * Ac 0 + 1 * Ac 5 = (-2) ∧ 1 * Bc 0 + 1 * Bc 5 = 0 ∧
    1 * Ac 4 + 0 * Ac 4 = 0 ∧ 1 * Bc 4 + 0 * Bc 4 = 9 ∧
    1 * Ac 1 + 0 * Ac 1 = 0 ∧ 1 * Bc 1 + 0 * Bc 1 = (-9) := by
  decide +kernel

theorem coord_le (x y : ℤ) (s : Fin 9) :
    2 * x ≤ 2 * F (x, y, s) + 8 ∧
    2 * (-x) ≤ 2 * F (x, y, s) + 8 ∧
    9 * y ≤ 1 * F (x, y, s) + 4 ∧
    9 * (-y) ≤ 1 * F (x, y, s) + 4 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := box_pairs
  have e0 : 1 * pot (x, y, s) 2 + 1 * pot (x, y, s) 3 =
      2 * x + 1 * Cc s 2 + 1 * Cc s 3 := by
    simp only [pot]; linear_combination x * p1 + y * p2
  have q0 := le_F (x, y, s) 2
  have r0 := le_F (x, y, s) 3
  have k0 := Cbound s 2
  have l0 := Cbound s 3
  have e1 : 1 * pot (x, y, s) 0 + 1 * pot (x, y, s) 5 =
      2 * (-x) + 1 * Cc s 0 + 1 * Cc s 5 := by
    simp only [pot]; linear_combination x * p3 + y * p4
  have q1 := le_F (x, y, s) 0
  have r1 := le_F (x, y, s) 5
  have k1 := Cbound s 0
  have l1 := Cbound s 5
  have e2 : 1 * pot (x, y, s) 4 + 0 * pot (x, y, s) 4 =
      9 * y + 1 * Cc s 4 + 0 * Cc s 4 := by
    simp only [pot]; linear_combination x * p5 + y * p6
  have q2 := le_F (x, y, s) 4
  have r2 := le_F (x, y, s) 4
  have k2 := Cbound s 4
  have l2 := Cbound s 4
  have e3 : 1 * pot (x, y, s) 1 + 0 * pot (x, y, s) 1 =
      9 * (-y) + 1 * Cc s 1 + 0 * Cc s 1 := by
    simp only [pot]; linear_combination x * p7 + y * p8
  have q3 := le_F (x, y, s) 1
  have r3 := le_F (x, y, s) 1
  have k3 := Cbound s 1
  have l3 := Cbound s 1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

def nearPt (x y : ℤ) (s : Fin 9) : Bool :=
  decide (4 < F (x, y, s) ∨ (x, y, s) = v0) ||
  E.any fun e => decide (e.1 = s ∧ F (x + e.2.2.1, y + e.2.2.2, e.2.1) + 1 = F (x, y, s))

def nearOK : Bool :=
  (List.range 17).all fun a => (List.range 1).all fun b =>
    (List.finRange 9).all fun s => nearPt ((a : ℤ) - 8) ((b : ℤ) - 0) s

theorem nearOK_eq : nearOK = true := by decide +kernel

theorem near_desc (v : V) (hF : F v ≤ 4) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  have h := nearOK_eq; unfold nearOK at h
  simp only [List.all_eq_true, List.mem_range, List.mem_finRange, forall_const, nearPt,
    Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  have h' := h (x + 8).toNat (by omega) (y + 0).toNat (by omega) s
  rw [show (((x + 8).toNat : ℕ) : ℤ) - 8 = x by omega,
      show (((y + 0).toNat : ℕ) : ℤ) - 0 = y by omega] at h'
  rcases h' with (h1 | h1) | ⟨e, he, hs, hfe⟩
  · omega
  · exact (hv h1).elim
  · have ha := adj_of_mem e he x y; rw [hs] at ha; exact ⟨_, ha, hfe⟩

theorem desc (v : V) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  by_cases hF : F v ≤ 4
  · exact near_desc v hF hv
  · exact far_desc v (by omega)

theorem dist_eq_of_potential {W : Type*} (H : SimpleGraph W) (w0 : W) (f : W → ℕ)
    (h0 : f w0 = 0) (hlip : ∀ u w, H.Adj u w → f w ≤ f u + 1)
    (hdesc : ∀ v, v ≠ w0 → ∃ w, H.Adj v w ∧ f w + 1 = f v) (v : W) :
    H.dist w0 v = f v := by
  have up : ∀ n v, f v = n → ∃ p : H.Walk w0 v, p.length = n := by
    intro n; induction n with
    | zero =>
      intro v hv; by_cases hv0 : v = w0
      · subst hv0; exact ⟨SimpleGraph.Walk.nil, rfl⟩
      · obtain ⟨w, -, hw⟩ := hdesc v hv0; omega
    | succ n ih =>
      intro v hv
      obtain ⟨w, hvw, hw⟩ := hdesc v (by rintro rfl; omega)
      obtain ⟨p, hp⟩ := ih w (by omega)
      exact ⟨p.concat hvw.symm, by rw [SimpleGraph.Walk.length_concat, hp]⟩
  have low : ∀ (u : W) (p : H.Walk u v), f v ≤ f u + p.length := by
    intro u p; induction p with
    | nil => simp
    | cons h p ih => rw [SimpleGraph.Walk.length_cons]; have := hlip _ _ h; omega
  obtain ⟨p, hp⟩ := up (f v) v rfl
  refine le_antisymm ((H.dist_le p).trans hp.le) ?_
  obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (G := H) ⟨p⟩
  have := low w0 q; omega

theorem dist_eq (v : V) : G.dist v0 v = (F v).toNat := by
  apply dist_eq_of_potential G v0 (fun v => (F v).toNat)
  · show (F v0).toNat = 0; decide
  · intro u w h; have := lip u w h; have := F_nonneg w; have := F_nonneg u
    show (F w).toNat ≤ (F u).toNat + 1; omega
  · intro v hv; obtain ⟨w, hw, he⟩ := desc v hv; refine ⟨w, hw, ?_⟩
    have := F_nonneg w; show (F w).toNat + 1 = (F v).toNat; omega

namespace Count

def ctabN (T B k : ℕ) : ℕ := T >>> (B * k) % 2 ^ B

def gcV (k : ℕ) : ℕ := ctabN 1642897 4 k

def gcN (k : ℕ) : ℤ := (gcV k : ℤ)

def gc (i : Fin 6) : ℤ := gcN i.val

def ApV (k : ℕ) : ℕ := ctabN 420 2 k

def ApN (k : ℕ) : ℤ := (ApV k : ℤ) - 1

def Ap (i : Fin 6) : ℤ := ApN i.val

def BpV (k : ℕ) : ℕ := ctabN 15261792 4 k

def BpN (k : ℕ) : ℤ := (BpV k : ℤ) - 7

def Bp (i : Fin 6) : ℤ := BpN i.val

def alV (k : ℕ) : ℕ := ctabN 420 2 k

def alN (k : ℕ) : ℤ := (alV k : ℤ) - 1

def al (i : Fin 6) : ℤ := alN i.val

def beV (k : ℕ) : ℕ := ctabN 1617 2 k

def beN (k : ℕ) : ℤ := (beV k : ℤ) - 1

def be (i : Fin 6) : ℤ := beN i.val

theorem prim : ∀ i : Fin 6, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧
    al i * Ap i + be i * Bp i = 1 := by
  decide +kernel

def Dm (i j : Fin 6) : ℤ := Ac j * Bp i - Bc j * Ap i

def ka (i j : Fin 6) : ℤ := Ac j * al i + Bc j * be i

theorem orient : ∀ i : Fin 6, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0 := by decide +kernel

def par (s : Fin 9) (i : Fin 6) (c u : ℤ) : V :=
  (al i * c + Bp i * u, be i * c - Ap i * u, s)

theorem pot_par (s : Fin 9) (i j : Fin 6) (c u : ℤ) :
    pot (par s i c u) j = ka i j * c + Dm i j * u + Cc s j := by
  simp only [pot, par, ka, Dm]
  ring

theorem par_inv (v : V) (i : Fin 6) :
    v = par v.2.2 i (Ap i * v.1 + Bp i * v.2.1) (be i * v.1 - al i * v.2.1) := by
  obtain ⟨x, y, s⟩ := v
  have hb := (prim i).2.2.2
  simp only [par, Prod.mk.injEq, and_true]
  constructor
  · linear_combination (-x) * hb
  · linear_combination (-y) * hb

theorem pot_lev (v : V) (i : Fin 6) : pot v i = gc i * (Ap i * v.1 + Bp i * v.2.1) + Cc v.2.2 i := by
  obtain ⟨h1, h2, -, -⟩ := prim i
  simp only [pot]
  rw [h1, h2]
  ring

theorem par_inj (s : Fin 9) (i : Fin 6) (c : ℤ) : Function.Injective (par s i c) := by
  intro u u' h
  simp only [par, Prod.mk.injEq] at h
  have hb := (prim i).2.2.2
  have h1 : Bp i * (u - u') = 0 := by linarith [h.1]
  have h2 : Ap i * (u - u') = 0 := by linarith [h.2.1]
  have h3 : (u - u') = (u - u') * (al i * Ap i + be i * Bp i) := by rw [hb, mul_one]
  have : u - u' = 0 := by
    rw [h3]
    linear_combination (al i) * h2 + (be i) * h1
  linarith

theorem F_attained (v : V) : ∃ k : Fin 6, pot v k = F v := by
  by_contra hne
  have h : ∀ k, pot v k ≤ F v - 1 := fun k => by
    have h1 := le_F v k
    have h2 : pot v k ≠ F v := fun e => hne ⟨k, e⟩
    omega
  have := F_le v (F v - 1) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5)
  omega

noncomputable def fi (v : V) : Fin 6 := Fin.find (fun k => pot v k = F v) (F_attained v)

theorem fi_spec (v : V) : pot v (fi v) = F v ∧ ∀ j, j < fi v → pot v j < F v :=
  ⟨Fin.find_spec (F_attained v), fun j hj =>
    lt_of_le_of_ne (le_F v j) (Fin.find_min (F_attained v) hj)⟩

theorem fi_iff (v : V) (i : Fin 6) : fi v = i ↔ pot v i = F v ∧ ∀ j, j < i → pot v j < F v := by
  constructor
  · rintro rfl
    exact fi_spec v
  · rintro ⟨h1, h2⟩
    obtain ⟨g1, g2⟩ := fi_spec v
    rcases lt_trichotomy (fi v) i with h | h | h
    · exact absurd g1 (ne_of_lt (h2 _ h))
    · exact h
    · exact absurd h1 (ne_of_lt (g2 _ h))

theorem ite01 (c : Prop) [Decidable c] : (0 : ℤ) ≤ (if c then 1 else 0) ∧ (if c then 1 else 0 : ℤ) ≤ 1 := by
  split_ifs <;> norm_num

theorem piece_iff (v : V) (i : Fin 6) (n : ℤ) :
    (F v = n ∧ fi v = i) ↔ (pot v i = n ∧ ∀ j, pot v j ≤ n - (if j < i then 1 else 0)) := by
  rw [fi_iff]
  constructor
  · rintro ⟨rfl, h1, h2⟩
    refine ⟨h1, fun j => ?_⟩
    split_ifs with hj
    · have := h2 j hj
      omega
    · have := le_F v j
      omega
  · rintro ⟨h1, h2⟩
    have h3 : ∀ j, pot v j ≤ n := fun j => le_trans (h2 j) (sub_le_self n (ite01 _).1)
    have hF : F v = n := le_antisymm (F_le_all v n h3) (h1 ▸ le_F v i)
    refine ⟨hF, hF ▸ h1, fun j hj => ?_⟩
    have := h2 j
    rw [if_pos hj] at this
    omega

theorem cert_ok : ∀ s : Fin 9, ∀ i j : Fin 6, nonadj i j →
    vec4 s i j (if i - 1 < i then 1 else 0) (if i + 1 < i then 1 else 0) 0 3 = true := by
  decide +kernel

def lev (s : Fin 9) (i : Fin 6) (n : ℤ) : ℤ := (n - Cc s i) / gc i

theorem lev_mul (s : Fin 9) (i : Fin 6) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    gc i * lev s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)

def Rb (s : Fin 9) (i j : Fin 6) (n : ℤ) : ℤ :=
  n - (if j < i then 1 else 0) - ka i j * lev s i n - Cc s j

def hi (s : Fin 9) (i : Fin 6) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)
def lo (s : Fin 9) (i : Fin 6) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))

theorem pot_le_iff (s : Fin 9) (i j : Fin 6) (n u : ℤ) :
    pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [pot_par, Rb]; constructor <;> intro h <;> linarith

theorem le_hi_iff (s : Fin 9) (i : Fin 6) (n u : ℤ) :
    u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (orient i).1, mul_comm]

theorem lo_le_iff (s : Fin 9) (i : Fin 6) (n u : ℤ) :
    lo s i n ≤ u ↔ Dm i (i + 1) * u ≤ Rb s i (i + 1) n := by
  have hd : 0 < -Dm i (i + 1) := by linarith [(orient i).2]
  rw [lo, neg_le, Int.le_ediv_iff_mul_le hd]; constructor <;> intro h <;> linarith

theorem ka_self (i : Fin 6) : ka i i = gc i := by
  obtain ⟨h1, h2, -, hb⟩ := prim i; rw [ka, h1, h2]; linear_combination (gc i) * hb

theorem Dm_self (i : Fin 6) : Dm i i = 0 := by
  obtain ⟨h1, h2, -, -⟩ := prim i; rw [Dm, h1, h2]; ring

theorem pot_par_self (s : Fin 9) (i : Fin 6) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    pot (par s i (lev s i n) u) i = n := by
  rw [pot_par, ka_self, Dm_self, lev_mul s i n hd]; ring

theorem par_piece (s : Fin 9) (i : Fin 6) (n u : ℤ) (hn : 3 ≤ n)
    (hd : (n - Cc s i) % gc i = 0) (h1 : lo s i n ≤ u) (h2 : u ≤ hi s i n) :
    ∀ j, pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) := by
  have hi' := pot_par_self s i n u hd
  have hh := (pot_le_iff s i (i - 1) n u).2 ((le_hi_iff s i n u).1 h2)
  have hk := (pot_le_iff s i (i + 1) n u).2 ((lo_le_iff s i n u).1 h1)
  intro j
  by_cases e1 : j = i - 1
  · rw [e1]; exact hh
  by_cases e2 : j = i
  · simp only [e2, hi', lt_irrefl, if_false, sub_zero, le_refl]
  by_cases e3 : j = i + 1
  · rw [e3]; exact hk
  by_contra hne
  exact vec4_contra (par s i (lev s i n) u) i j _ _ 0 3 (cert_ok s i j ⟨e1, e2, e3⟩)
    (by rw [hi']; exact hh) (by rw [hi']; exact hk)
    (by have := (ite01 (j < i)).2; omega) (by omega)

noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 4)) (1 * n + 4) ×ˢ
    (Finset.Icc (-(1 * n + 4)) (1 * n + 4) ×ˢ Finset.univ)

theorem mem_Bx (v : V) (n : ℤ) (h : F v ≤ n) : v ∈ Bx n := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  have h0 := F_nonneg (x, y, s)
  simp only [Bx, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  omega

noncomputable def PF (s : Fin 9) (i : Fin 6) (n : ℤ) : Finset V :=
  (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)

theorem piece_eq (s : Fin 9) (i : Fin 6) (n : ℤ) (hn : 3 ≤ n) :
    PF s i n = if (n - Cc s i) % gc i = 0 then
      (Finset.Icc (lo s i n) (hi s i n)).image (par s i (lev s i n)) else ∅ := by
  split_ifs with hd
  · ext v
    simp only [PF, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨-, hs, hv⟩
      obtain ⟨h1, h2⟩ := (piece_iff v i n).1 hv
      have hl : lev s i n = Ap i * v.1 + Bp i * v.2.1 := by
        rw [lev, ← h1, pot_lev, hs, Int.add_sub_cancel,
          Int.mul_ediv_cancel_left _ (ne_of_gt (prim i).2.2.1)]
      have hv' := par_inv v i
      rw [hs, ← hl] at hv'
      refine ⟨be i * v.1 - al i * v.2.1, ⟨?_, ?_⟩, hv'.symm⟩
      · rw [lo_le_iff, ← pot_le_iff, ← hv']
        exact h2 (i + 1)
      · rw [le_hi_iff, ← pot_le_iff, ← hv']
        exact h2 (i - 1)
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      have hp := par_piece s i n u hn hd h1 h2
      have hv := (piece_iff (par s i (lev s i n) u) i n).2 ⟨pot_par_self s i n u hd, hp⟩
      exact ⟨mem_Bx _ n (le_of_eq hv.1), rfl, hv⟩
  · rw [PF]
    apply Finset.filter_false_of_mem
    rintro v - ⟨hs, hv⟩
    obtain ⟨h1, -⟩ := (piece_iff v i n).1 hv
    apply hd
    rw [← hs, ← h1, pot_lev, Int.add_sub_cancel, Int.mul_emod_right]

def inner (s : Fin 9) (i : Fin 6) (n : ℤ) : ℤ :=
  if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0

theorem card_piece (s : Fin 9) (i : Fin 6) (n : ℤ) (hn : 3 ≤ n) :
    (PF s i n).card = (inner s i n).toNat := by
  rw [piece_eq s i n hn, inner]
  split_ifs
  · rw [Finset.card_image_of_injective _ (par_inj s i _), Int.card_Icc]
  · rfl

noncomputable def cnt (n : ℤ) : ℕ := Set.ncard {v : V | F v = n}

theorem cnt_eq_card (n : ℤ) : cnt n = ((Bx n).filter (fun v => F v = n)).card := by
  rw [cnt, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter]
  exact ⟨fun h => ⟨mem_Bx v n (le_of_eq h), h⟩, fun h => h.2⟩

theorem cnt_eq_sum (n : ℤ) : cnt n = ∑ p : Fin 9 × Fin 6, (PF p.1 p.2 n).card := by
  rw [cnt_eq_card, Finset.card_eq_sum_card_fiberwise (f := fun v => (v.2.2, fi v))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [PF, Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro v _
  constructor
  · rintro ⟨h1, h2⟩
    rw [← h2]
    exact ⟨rfl, h1, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, by rw [h1, h3]⟩

def S (n : ℤ) : ℤ := ∑ p : Fin 9 × Fin 6, inner p.1 p.2 n

def LqV (k : ℕ) : ℕ := ctabN 9541913 4 k

def LqN (k : ℕ) : ℤ := (LqV k : ℤ)

def Lq (i : Fin 6) : ℤ := LqN i.val

def mhV (k : ℕ) : ℕ := ctabN 1560 2 k

def mhN (k : ℕ) : ℤ := (mhV k : ℤ)

def mh (i : Fin 6) : ℤ := mhN i.val

def mkV (k : ℕ) : ℕ := ctabN 585 2 k

def mkN (k : ℕ) : ℤ := (mkV k : ℤ)

def mk (i : Fin 6) : ℤ := mkN i.val

theorem shift_ok : ∀ i : Fin 6, (9 : ℤ) = gc i * Lq i ∧
    9 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧
    9 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := by
  decide +kernel

theorem inner_shift (s : Fin 9) (i : Fin 6) (n : ℤ) :
    inner s i (n + 9) = inner s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := shift_ok i
  have hg := (prim i).2.2.1
  have hx : n + 9 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 9 - Cc s i) % gc i = (n - Cc s i) % gc i := by
    rw [hx, Int.add_mul_emod_self_left]
  have hl : lev s i (n + 9) = lev s i n + Lq i := by
    rw [lev, lev, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 9) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by
    rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 9) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by
    rw [← e2]; simp only [Rb, hl]; ring
  rw [inner, inner, hm]
  split_ifs
  · simp only [hi, lo, r1, r2]
    rw [Int.add_mul_ediv_left _ _ (ne_of_gt (orient i).1),
      Int.add_mul_ediv_left _ _ (ne_of_gt (show 0 < -Dm i (i + 1) by linarith [(orient i).2]))]
    ring
  · ring

def Gs (n : ℤ) : ℤ :=
  ∑ q : Fin 9 × Fin 6, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)

theorem S_shift (n : ℤ) : S (n + 9) = S n + Gs n := by
  simp only [S, Gs, inner_shift, Finset.sum_add_distrib]

theorem Gs_periodic (x q : ℤ) : Gs (x + 9 * q) = Gs x := by
  simp only [Gs]
  refine Finset.sum_congr rfl fun r _ => ?_
  have e : x + 9 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (Lq r.2 * q) := by
    linear_combination q * (shift_ok r.2).1
  rw [e, Int.add_mul_emod_self_left]

theorem mhk_nonneg : ∀ i : Fin 6, 0 ≤ mh i + mk i := by decide +kernel

def pcS (c : ℕ) : Fin 9 := ⟨c / 6 % 9, Nat.mod_lt _ (by norm_num)⟩
def pcI (c : ℕ) : Fin 6 := ⟨c % 6, Nat.mod_lt _ (by norm_num)⟩

theorem pc_eq (s : Fin 9) (i : Fin 6) :
    pcS (i.val + 6 * s.val) = s ∧ pcI (i.val + 6 * s.val) = i := by
  have := s.isLt; have := i.isLt
  exact ⟨Fin.ext (by dsimp [pcS]; omega), Fin.ext (by dsimp [pcI]; omega)⟩

def gsN (c : ℕ) (n : ℤ) : ℤ :=
  if (n - Cc (pcS c) (pcI c)) % gc (pcI c) = 0 then mh (pcI c) + mk (pcI c) else 0

theorem gsN_eq (s : Fin 9) (i : Fin 6) (n : ℤ) :
    gsN (i.val + 6 * s.val) n = (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨hs, hi⟩ := pc_eq s i; simp only [gsN, hs, hi]

def GsN (n : ℤ) : ℤ := ((List.range (9 * 6)).map fun c => gsN c n).sum

def innerN (c : ℕ) (n : ℤ) : ℤ := inner (pcS c) (pcI c) n

theorem innerN_eq (s : Fin 9) (i : Fin 6) (n : ℤ) :
    innerN (i.val + 6 * s.val) n = inner s i n := by
  obtain ⟨hs, hi⟩ := pc_eq s i; simp only [innerN, hs, hi]

theorem sum_range_list (f : ℕ → ℤ) (N : ℕ) :
    ∑ c ∈ Finset.range N, f c = ((List.range N).map f).sum := by
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, ← Multiset.coe_range, Multiset.map_coe,
    Multiset.sum_coe]

def STN (n : ℤ) : ℤ := ((List.range (9 * 6)).map fun c => innerN c n).sum

theorem S_eq_STN (n : ℤ) : S n = STN n := by
  rw [S, STN, Fintype.sum_equiv finProdFinEquiv (fun q : Fin 9 × Fin 6 => inner q.1 q.2 n)
    (fun c : Fin (9 * 6) => innerN c.val n) (fun q => (innerN_eq q.1 q.2 n).symm),
    Fin.sum_univ_eq_sum_range (fun c => innerN c n) (9 * 6), sum_range_list]

theorem Gs_eq_GsN (n : ℤ) : Gs n = GsN n := by
  rw [Gs, GsN, Fintype.sum_equiv finProdFinEquiv
    (fun q : Fin 9 × Fin 6 => if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)
    (fun c : Fin (9 * 6) => gsN c.val n) (fun q => (gsN_eq q.1 q.2 n).symm),
    Fin.sum_univ_eq_sum_range (fun c => gsN c n) (9 * 6), sum_range_list]

def dtabV (k : ℕ) : ℕ := ctabN 12581484673289004 6 k

def tblV (k : ℕ) : ℕ := ctabN 12563257563869764 6 k

def initV (k : ℕ) : ℕ := ctabN 1 1 k

def dv (t : ℕ) : ℕ := dtabV (t % 9)

def b (n : ℕ) : ℕ :=
  if n < 1 then initV n else dv (n - 1) * ((n - 1) / 9) + tblV ((n - 1) % 9)

theorem b_step (n : ℕ) (hn : 1 ≤ n) : b (n + 9) = b n + dv (n - 1) := by
  rw [b, b, if_neg (show ¬ (n + 9 < 1) by omega), if_neg (show ¬ (n < 1) by omega),
    show n + 9 - 1 = n - 1 + 9 by omega, dv, dv, Nat.add_mod_right,
    Nat.add_div_right _ (by norm_num : 0 < 9)]
  ring

theorem b_shift (n : ℕ) (hn : 1 ≤ n) : b (n + 9) = b n + 1 * dv (n - 1) := by
  rw [b, b, if_neg (show ¬ (n + 9 < 1) by omega), if_neg (show ¬ (n < 1) by omega),
    show n + 9 - 1 = n - 1 + 9 * 1 by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 9)]
  ring

theorem grow_base : ∀ t : ℕ, t < 9 → 1 * (dv t : ℤ) = GsN (((1 + t) % 9 : ℕ) : ℤ) := by
  decide +kernel

theorem grow (n : ℕ) (_hn : 1 ≤ n) : 1 * (dv (n - 1) : ℤ) = Gs n := by
  have h1 := grow_base ((n - 1) % 9) (Nat.mod_lt _ (by norm_num))
  have e1 : dv ((n - 1) % 9) = dv (n - 1) := by
    rw [dv, dv, Nat.mod_mod_of_dvd _ (by norm_num : 9 ∣ 9)]
  have e2 : (1 + (n - 1) % 9) % 9 = n % 9 := by omega
  rw [e1, e2, ← Gs_eq_GsN] at h1
  rw [h1]
  have e3 : (((n % 9 : ℕ) : ℤ) + 9 * ((n / 9 : ℕ) : ℤ)) = n := by omega
  rw [← e3, Gs_periodic]

theorem period_ok : ∀ r : ℕ, r < 9 →
    ((List.range (9 * 6)).all fun c => decide (0 ≤ innerN c (3 + (r : ℤ)))) = true ∧
      STN (3 + (r : ℤ)) = b (3 + r) := by
  decide +kernel

theorem inner_nonneg (s : Fin 9) (i : Fin 6) (n : ℤ) (hn : 3 ≤ n) : 0 ≤ inner s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 3 + t := ⟨(n - 3).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 9
    · rw [← innerN_eq]
      have hc : i.val + 6 * s.val < 9 * 6 := by have := i.isLt; have := s.isLt; omega
      exact of_decide_eq_true (List.all_eq_true.1 (period_ok t ht).1 _ (List.mem_range.2 hc))
    · have := ih (t - 9) (by omega) (by omega)
      have e : (3 : ℤ) + t = (3 + (t - 9 : ℕ)) + 9 := by
        push_cast [Nat.cast_sub (by omega : 9 ≤ t)]; ring
      rw [e, inner_shift]
      have hpos := mhk_nonneg i
      split_ifs <;> linarith

theorem cnt_eq_S (n : ℤ) (hn : 3 ≤ n) : (cnt n : ℤ) = S n := by
  rw [cnt_eq_sum, S, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [card_piece p.1 p.2 n hn]
  exact Int.toNat_of_nonneg (inner_nonneg p.1 p.2 n hn)

theorem S_eq_b (n : ℕ) (hn : 3 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 12
    · obtain ⟨r, rfl⟩ : ∃ r, n = 3 + r := ⟨n - 3, by omega⟩
      rw [S_eq_STN]; push_cast; exact (period_ok r (by omega)).2
    · have h1 := ih (n - 9) (by omega) (by omega)
      have h2 := S_shift ((n - 9 : ℕ) : ℤ)
      have h3 := b_shift (n - 9) (by omega)
      have h4 := grow (n - 9) (by omega)
      rw [show n - 9 + 9 = n by omega] at h3
      rw [show ((n - 9 : ℕ) : ℤ) + 9 = n by omega] at h2
      rw [h2, h1, h3]; push_cast; linarith

theorem small_box (x y : ℤ) (s : Fin 9) (h : F (x, y, s) ≤ 2) :
    -6 ≤ x ∧ x ≤ 6 ∧ -0 ≤ y ∧ y ≤ 0 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  omega

def smallV : List (V × ℤ) :=
  [((0, 0, 7), 0), (((-1), 0, 7), 1), ((0, 0, 5), 1), ((0, 0, 8), 1), ((1, 0, 7), 1), (((-2), 0, 7), 2), (((-1), 0, 3), 2), (((-1), 0, 5), 2), (((-1), 0, 8), 2), ((0, 0, 3), 2), ((0, 0, 6), 2), ((1, 0, 5), 2), ((1, 0, 8), 2), ((2, 0, 7), 2)]

def smallL : List V := smallV.map Prod.fst

theorem smallV_ok : (smallV.all fun q => decide (F q.1 = q.2)) = true := by
  decide +kernel

def smallOK : Bool :=
  (List.range 13).all fun a => (List.range 1).all fun b =>
    (List.finRange 9).all fun s =>
      decide (2 < F ((a : ℤ) - 6, (b : ℤ) - 0, s) ∨
        ((a : ℤ) - 6, (b : ℤ) - 0, s) ∈ smallL)

theorem smallOK_eq : smallOK = true := by decide +kernel

theorem small_mem (v : V) (hF : F v ≤ 2) : v ∈ smallL := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨hx1, hx2, hy1, hy2⟩ := small_box x y s hF
  have h := smallOK_eq; unfold smallOK at h
  simp only [List.all_eq_true, List.mem_range, List.mem_finRange, forall_const, decide_eq_true_eq] at h
  have h' := h (x + 6).toNat (by omega) (y + 0).toNat (by omega) s
  rw [show (((x + 6).toNat : ℕ) : ℤ) - 6 = x by omega,
      show (((y + 0).toNat : ℕ) : ℤ) - 0 = y by omega] at h'
  rcases h' with h1 | h1
  · omega
  · exact h1

theorem cnt_small (n : ℤ) (hn : n ≤ 2) :
    cnt n = (((smallV.filter (fun q => decide (q.2 = n))).map Prod.fst).toFinset).card := by
  rw [cnt, ← Set.ncard_coe_finset]
  congr 1
  ext v
  have hv := smallV_ok
  simp only [List.all_eq_true, decide_eq_true_eq] at hv
  simp only [Set.mem_ofPred_eq, List.coe_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (small_mem v (by omega))
    exact ⟨q, ⟨hq, by rw [← hv q hq]; exact h⟩, rfl⟩
  · rintro ⟨q, ⟨hq, h2⟩, rfl⟩
    rw [hv q hq]
    exact h2

theorem small_ok : ∀ n : ℕ, n < 3 →
    (((smallV.filter (fun q => decide (q.2 = (n : ℤ)))).map Prod.fst).toFinset).card = b n := by
  decide +kernel

theorem a_eq_cnt (n : ℕ) : a n = cnt n := by
  rw [a, cnt]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, dist_eq]
  have := F_nonneg v
  omega

theorem a_eq_S (n : ℕ) (hn : 3 ≤ n) : (a n : ℤ) = S n := by
  rw [a_eq_cnt]
  exact cnt_eq_S n (by exact_mod_cast hn)

theorem a_eq_b (n : ℕ) : a n = b n := by
  rcases (show n < 3 ∨ 3 ≤ n by omega) with h | h
  · rw [a_eq_cnt, cnt_small _ (by omega)]
    exact small_ok n h
  · have h1 := a_eq_S n h
    rw [S_eq_b n h] at h1
    exact_mod_cast h1

theorem drec_base : ∀ t : ℕ, t < 9 → (dv (t + 10) : ℤ) = (dv (t + 9) : ℤ) + (dv (t + 1) : ℤ) - (dv (t + 0) : ℤ) := by
  decide +kernel

theorem drec (t : ℕ) : (dv (t + 10) : ℤ) = (dv (t + 9) : ℤ) + (dv (t + 1) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 9 + o) := fun o => by
    rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 1, e 9, e 10]
  exact drec_base (t % 9) (Nat.mod_lt _ (by norm_num))

theorem recur_base : ∀ q : ℕ, q < 9 → (b (q + 11) : ℤ) = b (q + 10) + b (q + 2) - b (q + 1) := by
  decide +kernel

theorem b_recur (q : ℕ) : (b (q + 11) : ℤ) = b (q + 10) + b (q + 2) - b (q + 1) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 9 ∨ 9 ≤ q by omega) with hq | hq
    · exact recur_base q hq
    · obtain ⟨v, rfl⟩ : ∃ v, q = v + 9 := ⟨q - 9, by omega⟩
      have h0 : (b (v + 11) : ℤ) = b (v + 10) + b (v + 2) - b (v + 1) := ih (v + 0) (by omega)
      have s1 : b (v + 10) = b (v + 1) + dv (v + 0) := by
        have h := b_step (v + 1) (by omega)
        rw [show v + 1 + 9 = v + 10 by omega,
          show v + 1 - 1 = v + 0 by omega] at h
        exact h
      have s2 : b (v + 11) = b (v + 2) + dv (v + 1) := by
        have h := b_step (v + 2) (by omega)
        rw [show v + 2 + 9 = v + 11 by omega,
          show v + 2 - 1 = v + 1 by omega] at h
        exact h
      have s10 : b (v + 19) = b (v + 10) + dv (v + 9) := by
        have h := b_step (v + 10) (by omega)
        rw [show v + 10 + 9 = v + 19 by omega,
          show v + 10 - 1 = v + 9 by omega] at h
        exact h
      have s11 : b (v + 20) = b (v + 11) + dv (v + 10) := by
        have h := b_step (v + 11) (by omega)
        rw [show v + 11 + 9 = v + 20 by omega,
          show v + 11 - 1 = v + 10 by omega] at h
        exact h
      have hd := drec v
      show (b (v + 20) : ℤ) = b (v + 19) + b (v + 11) - b (v + 10)
      omega

theorem recur : ∀ n : ℕ, 10 < n → (a n : ℤ) = a (n - 1) + a (n - 9) - a (n - 10) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 11 := ⟨n - 11, by omega⟩
  rw [show q + 11 - 1 = q + 10 by omega, show q + 11 - 9 = q + 2 by omega, show q + 11 - 10 = q + 1 by omega]
  simp only [a_eq_b]
  exact b_recur q

theorem gf_base : ∀ n : ℕ, n < 11 → 1 * (b n : ℤ) - 1 * (if 1 ≤ n then (b (n - 1) : ℤ) else 0) - 1 * (if 9 ≤ n then (b (n - 9) : ℤ) else 0) + 1 * (if 10 ≤ n then (b (n - 10) : ℤ) else 0) = (if n = 0 then (1 : ℤ) else 0) + (if n = 1 then (1 : ℤ) else 0) * 3 + (if n = 2 then (1 : ℤ) else 0) * 5 + (if n = 3 then (1 : ℤ) else 0) * 6 + (if n = 4 then (1 : ℤ) else 0) * 5 + (if n = 5 then (1 : ℤ) else 0) * 4 + (if n = 6 then (1 : ℤ) else 0) * 5 + (if n = 7 then (1 : ℤ) else 0) * 6 + (if n = 8 then (1 : ℤ) else 0) * 5 + (if n = 9 then (1 : ℤ) else 0) * 3 + (if n = 10 then (1 : ℤ) else 0) * 1 := by
  decide +kernel

open PowerSeries in
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 10 - X ^ 9 - X + 1) =
      (X + 1) ^ 2 * (X ^ 8 + X ^ 7 + 2 * X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + 2 * X ^ 2 + X + 1) := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  have e1 : A * (X ^ 10 - X ^ 9 - X + 1) = C 1 * A - C 1 * (A * X ^ 1) - C 1 * (A * X ^ 9) + C 1 * (A * X ^ 10) := by
    simp only [map_one]
    ring
  have e2 : ((X + 1) ^ 2 * (X ^ 8 + X ^ 7 + 2 * X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + 2 * X ^ 2 + X + 1) : ℚ⟦X⟧) = C 1 + X ^ 1 * C 3 + X ^ 2 * C 5 + X ^ 3 * C 6 + X ^ 4 * C 5 + X ^ 5 * C 4 + X ^ 6 * C 5 + X ^ 7 * C 6 + X ^ 8 * C 5 + X ^ 9 * C 3 + X ^ 10 * C 1 := by
    simp only [map_ofNat, map_one]
    ring
  rw [e1, e2]
  ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, a_eq_b]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow',
    coeff_C, hc]
  rcases Nat.lt_or_ge n 11 with hn | hn
  · have h := congrArg (fun z : ℤ => (z : ℚ)) (gf_base n hn)
    push_cast at h
    linarith
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 11 := ⟨n - 11, by omega⟩
    have h : (b (q + 11) : ℤ) = b (q + 10) + b (q + 2) - b (q + 1) := b_recur (q + 0)
    have hq := congrArg (fun z : ℤ => (z : ℚ)) h
    push_cast at hq
    simp only [show q + 11 - 1 = q + 10 by omega, show q + 11 - 9 = q + 2 by omega, show q + 11 - 10 = q + 1 by omega, show 1 ≤ q + 11 by omega, show 9 ≤ q + 11 by omega, show 10 ≤ q + 11 by omega, show ¬ q + 11 = 0 by omega, show ¬ q + 11 = 1 by omega, show ¬ q + 11 = 2 by omega, show ¬ q + 11 = 3 by omega, show ¬ q + 11 = 4 by omega, show ¬ q + 11 = 5 by omega, show ¬ q + 11 = 6 by omega, show ¬ q + 11 = 7 by omega, show ¬ q + 11 = 8 by omega, show ¬ q + 11 = 9 by omega, show ¬ q + 11 = 10 by omega, if_true, if_false]
    linear_combination (1) * hq

end Count
end OMA.S_oeis_a313241

theorem OMA.solution : type_of% @OMA.S_oeis_a313241.main :=
  ⟨OMA.S_oeis_a313241.Count.gf, OMA.S_oeis_a313241.Count.recur⟩
