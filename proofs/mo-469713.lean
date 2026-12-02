import OMAStatements.S_mo_469713

/-!
# MO 469713: a loopless multigraph with no nonempty 6-regular subgraph

The modular seed uses the exponent-six case of Gao, Geroldinger, Wang and Zeng,
arXiv:2611.24775v3, Section 3 (Lemma 3.1 and the proof of Theorem 1.1).
The graph construction has one forcing path for each row of the modular instance.
Coordinate paths of multiplicity five cancel in the difference of the two vertex
class degree sums. It is therefore enough to rule out a nonempty zero selection
of rows modulo six.
-/

open scoped BigOperators

namespace C6Seed469713


abbrev WRow := (Fin 3 × Fin 5) ⊕ Fin 4
abbrev SeedRow := (Fin 3 × WRow) ⊕ ((Fin 2 × Fin 4) ⊕ ((Fin 3 × Fin 2) ⊕ ((Fin 2 × Fin 2) ⊕ Unit)))
abbrev SeedCol := (Fin 3 × Fin 4) ⊕ (Fin 2 ⊕ Unit)

def q17 (r : WRow) (c : Fin 4) : ℕ :=
  match r with
  | .inl (j, p) => if c.val = 3 then (if 2 ≤ p.val then 1 else 0)
    else if c.val = j.val then 1 else 0
  | .inr p => if p.val = 3 then (if c.val = 3 then 4 else 1)
    else if c.val = 3 then 1 else 0

def q15 (l : Fin 2) (c : Fin 4) : ℕ :=
  if c.val = 3 ∨ c.val = l.val then 5 else if c.val = l.val + 1 then 1 else 0

def up (i : Fin 2) : Fin 3 := ⟨i.val, by have := i.isLt; omega⟩

def q0 (r : SeedRow) (c : SeedCol) : ℕ :=
  match r, c with
  | .inl (i, w), .inl (j, t) => if i = j then q17 w t else 0
  | .inr (.inl (i, _)), .inr (.inl j) => if i = j then 1 else 0
  | .inr (.inr (.inl (i, l))), .inl (j, t) => if i = j then q15 l t else 0
  | .inr (.inr (.inl (i, _))), .inr (.inl j) => if i = up j then 3 else 0
  | .inr (.inr (.inl _)), .inr (.inr _) => 1
  | .inr (.inr (.inr (.inl (i, _)))), .inr (.inl j) => if i = j then 2 else 0
  | .inr (.inr (.inr (.inl _))), .inr (.inr _) => 1
  | .inr (.inr (.inr (.inr _))), .inl (_, t) => if t.val = 3 then 5 else 0
  | .inr (.inr (.inr (.inr _))), .inr (.inl _) => 5
  | .inr (.inr (.inr (.inr _))), .inr (.inr _) => 1
  | _, _ => 0

theorem q83 : Fintype.card SeedRow = 76 := by decide
theorem q84 : Fintype.card SeedCol = 15 := by decide

def q3 (w : WRow → ℕ) (j : Fin 3) : ℕ := w (.inl (j, 0)) + w (.inl (j, 1))
def q1 (w : WRow → ℕ) (j : Fin 3) : ℕ := w (.inl (j, 2)) + w (.inl (j, 3)) + w (.inl (j, 4))
def q29 (w : WRow → ℕ) : ℕ := w (.inr 0) + w (.inr 1) + w (.inr 2)
def q2 (w : WRow → ℕ) : ℕ := w (.inr 3)

theorem q49 (w : WRow → ℕ) (h : ∀ i, w i ≤ 1) (j : Fin 3) :
    q3 w j ≤ 2 := by
  have h0 := h (.inl (j, 0))
  have h1 := h (.inl (j, 1))
  unfold q3
  omega

theorem q50 (w : WRow → ℕ) (h : ∀ i, w i ≤ 1) (j : Fin 3) :
    q1 w j ≤ 3 := by
  have h0 := h (.inl (j, 2))
  have h1 := h (.inl (j, 3))
  have h2 := h (.inl (j, 4))
  unfold q1
  omega

theorem q76 (w : WRow → ℕ) (h : ∀ i, w i ≤ 1) : q29 w ≤ 3 := by
  have h0 := h (.inr 0)
  have h1 := h (.inr 1)
  have h2 := h (.inr 2)
  unfold q29
  omega

theorem q77 (w : WRow → ℕ)
    (hz : q2 w = 0) (hf : q29 w = 0)
    (ha : ∀ i, q3 w i = 0) (hb : ∀ i, q1 w i = 0) : ∀ r, w r = 0 := by
  intro r
  rcases r with ⟨i, j⟩ | j
  · have h₁ := ha i
    have h₂ := hb i
    unfold q3 at h₁
    unfold q1 at h₂
    fin_cases j <;> first
    | (change w (.inl (i, 0)) = 0; omega)
    | (change w (.inl (i, 1)) = 0; omega)
    | (change w (.inl (i, 2)) = 0; omega)
    | (change w (.inl (i, 3)) = 0; omega)
    | (change w (.inl (i, 4)) = 0; omega)
  · unfold q29 at hf
    unfold q2 at hz
    fin_cases j <;> first
    | (change w (.inr 0) = 0; omega)
    | (change w (.inr 1) = 0; omega)
    | (change w (.inr 2) = 0; omega)
    | (change w (.inr 3) = 0; omega)

theorem q96 (w : WRow → ℕ) :
    ∑ r : WRow, w r * q17 r 0 = q2 w + q3 w 0 + q1 w 0 := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ, q17,
    q2, q3, q1]
  omega

theorem q97 (w : WRow → ℕ) :
    ∑ r : WRow, w r * q17 r 1 = q2 w + q3 w 1 + q1 w 1 := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ, q17,
    q2, q3, q1]
  omega

theorem q98 (w : WRow → ℕ) :
    ∑ r : WRow, w r * q17 r 2 = q2 w + q3 w 2 + q1 w 2 := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ, q17,
    q2, q3, q1]
  omega

theorem q99 (w : WRow → ℕ) :
    ∑ r : WRow, w r * q17 r 3 =
      4 * q2 w + q1 w 0 + q1 w 1 + q1 w 2 + q29 w := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ, q17,
    q2, q29, q1]
  omega

theorem q85 (t r : ℕ) (ht : t ≤ 5) (_hr : r ≤ 7) (h : (t+r) % 6 = 0) :
    t = (6-r%6)%6 := by omega

set_option maxHeartbeats 1000000 in
theorem q108 (w : WRow → ℕ) (hw : ∀ r, w r ≤ 1)
    (x l₀ l₁ : ℕ) (hx : x ≤ 1) (hl₀ : l₀ ≤ 1) (hl₁ : l₁ ≤ 1)
    (h₀ : (q2 w + q3 w 0 + q1 w 0 + 5*l₀) % 6 = 0)
    (h₁ : (q2 w + q3 w 1 + q1 w 1 + l₀ + 5*l₁) % 6 = 0)
    (h₂ : (q2 w + q3 w 2 + q1 w 2 + l₁) % 6 = 0)
    (h₃ : (4*q2 w + q1 w 0 + q1 w 1 + q1 w 2 + q29 w +
      5*(x+l₀+l₁)) % 6 = 0) :
    x+l₀+l₁ ≠ 2 ∧ (x+l₀+l₁ = 0 → ∀ r, w r = 0) := by
  have hz : q2 w ≤ 1 := hw (.inr 3)
  have hf := q76 w hw
  have ha₀ := q49 w hw 0
  have ha₁ := q49 w hw 1
  have ha₂ := q49 w hw 2
  have hb₀ := q50 w hw 0
  have hb₁ := q50 w hw 1
  have hb₂ := q50 w hw 2
  have zz : q2 w = 0 ∨ q2 w = 1 := by omega
  have rr₀ := q85 (q3 w 0+q1 w 0) (q2 w+5*l₀)
    (by omega) (by omega) (by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h₀)
  have rr₁ := q85 (q3 w 1+q1 w 1) (q2 w+l₀+5*l₁)
    (by omega) (by omega) (by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h₁)
  have rr₂ := q85 (q3 w 2+q1 w 2) (q2 w+l₁)
    (by omega) (by omega) (by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h₂)
  clear h₀ h₁ h₂
  constructor
  · intro hh
    have hp : (l₀=0 ∧ l₁=1) ∨ (l₀=1 ∧ l₁=0) ∨ (l₀=1 ∧ l₁=1) := by omega
    rcases zz with zz | zz <;>
      rcases hp with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ <;>
      simp [zz,p,q] at rr₀ rr₁ rr₂ h₃ <;> omega
  · intro hh
    have h₀ : l₀ = 0 := by omega
    have h₁ : l₁ = 0 := by omega
    have hzs : q2 w = 0 := by
      rcases zz with zz | zz
      · exact zz
      · simp [zz,h₀,h₁] at rr₀ rr₁ rr₂ h₃
        omega
    simp [hzs,h₀,h₁] at rr₀ rr₁ rr₂ h₃
    apply q77 w hzs (by omega)
    · intro i
      fin_cases i <;> first
      | (change q3 w 0 = 0; omega)
      | (change q3 w 1 = 0; omega)
      | (change q3 w 2 = 0; omega)
    · intro i
      fin_cases i <;> first
      | (change q1 w 0 = 0; omega)
      | (change q1 w 1 = 0; omega)
      | (change q1 w 2 = 0; omega)

theorem q86 (x a b f : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) (hf : f ≤ 4)
    (hW : x+b ≠ 2) (hF : (f + 5*x + 3*b + 2*a) % 6 = 0) :
    (x = 0 → a+b ≤ 2) ∧ (x = 1 → (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2)) := by
  constructor
  · intro hx
    by_contra! hh
    have ba : b = 1 ∧ a = 2 := by omega
    omega
  · intro hx
    have hb' : b = 0 ∨ b = 2 := by omega
    refine ⟨?_, hb'⟩
    rcases hb' with hb' | hb' <;> omega

set_option maxHeartbeats 1000000 in
theorem q53 (x a₀ a₁ b₀ b₁ b₂ f₀ f₁ : ℕ)
    (hx : x ≤ 1) (ha₀ : a₀ ≤ 2) (ha₁ : a₁ ≤ 2)
    (hb₀ : b₀ ≤ 2) (hb₁ : b₁ ≤ 2) (hb₂ : b₂ ≤ 2)
    (hf₀ : f₀ ≤ 4) (hf₁ : f₁ ≤ 4)
    (hw₀ : x+b₀ ≠ 2) (hw₁ : x+b₁ ≠ 2) (hw₂ : x+b₂ ≠ 2)
    (hF₀ : (f₀+5*x+3*b₀+2*a₀) % 6 = 0)
    (hF₁ : (f₁+5*x+3*b₁+2*a₁) % 6 = 0)
    (hU : (x+a₀+a₁+b₀+b₁+b₂) % 6 = 0) :
    x+a₀+a₁+b₀+b₁+b₂+f₀+f₁ = 0 := by
  obtain ⟨h₀,h₀'⟩ := q86 x a₀ b₀ f₀ ha₀ hb₀ hf₀ hw₀ hF₀
  obtain ⟨h₁,h₁'⟩ := q86 x a₁ b₁ f₁ ha₁ hb₁ hf₁ hw₁ hF₁
  by_cases hx0 : x = 0
  · have hx₀ := h₀ hx0
    have hx₁ := h₁ hx0
    have hb₂' : b₂ ≤ 1 := by omega
    have ht : x+a₀+a₁+b₀+b₁+b₂ = 0 := by omega
    have ea₀ : a₀ = 0 := by omega
    have ea₁ : a₁ = 0 := by omega
    have eb₀ : b₀ = 0 := by omega
    have eb₁ : b₁ = 0 := by omega
    simp [hx0,ea₀,ea₁,eb₀,eb₁] at hF₀ hF₁
    have ef₀ : f₀ = 0 := by omega
    have ef₁ : f₁ = 0 := by omega
    omega
  · have hx1 : x = 1 := by omega
    obtain ⟨a0,b0⟩ := h₀' hx1
    obtain ⟨a1,b1⟩ := h₁' hx1
    have hb₂' : b₂ = 0 ∨ b₂ = 2 := by omega
    have ha₀' : a₀ % 2 = 0 := by omega
    have ha₁' : a₁ % 2 = 0 := by omega
    have hb₀' : b₀ % 2 = 0 := by omega
    have hb₁' : b₁ % 2 = 0 := by omega
    have hb₂'' : b₂ % 2 = 0 := by omega
    omega



theorem q68 {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (a : A) (f : A → B → ℕ) :
    (∑ i, ∑ j, if i = a then f i j else 0) = ∑ j, f a j := by
  calc
    _ = ∑ i, if i = a then (∑ j, f i j) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = a <;> simp [h]
    _ = _ := by simp

theorem q22 {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (a : A) (f : A → B → ℕ) :
    (∑ i, ∑ j, if a = i then f i j else 0) = ∑ j, f a j := by
  calc
    _ = ∑ i, if a = i then (∑ j, f i j) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : a = i <;> simp [h]
    _ = _ := by simp

def q67 (m : SeedRow → ℕ) (g : Fin 3) (r : WRow) := m (.inl (g, r))
def q10 (m : SeedRow → ℕ) := m (.inr (.inr (.inr (.inr PUnit.unit))))
def q9 (m : SeedRow → ℕ) (g : Fin 3) (l : Fin 2) := m (.inr (.inr (.inl (g, l))))
def q55 (m : SeedRow → ℕ) (g : Fin 2) (l : Fin 2) := m (.inr (.inr (.inr (.inl (g, l)))))
def q23 (m : SeedRow → ℕ) (g : Fin 2) (l : Fin 4) := m (.inr (.inl (g,l)))

def sc (m : SeedRow → ℕ) (g : Fin 3) := q9 m g 0 + q9 m g 1
def ec (m : SeedRow → ℕ) (g : Fin 2) := q55 m g 0 + q55 m g 1
def fc (m : SeedRow → ℕ) (g : Fin 2) :=
  q23 m g 0 + q23 m g 1 + q23 m g 2 + q23 m g 3

theorem q100 (m : SeedRow → ℕ) (g : Fin 3) (j : Fin 4) :
    ∑ r : SeedRow, m r * q0 r (.inl (g, j)) =
      (∑ r : WRow, q67 m g r * q17 r j) +
      (∑ l : Fin 2, q9 m g l * q15 l j) +
      q10 m * (if j.val = 3 then 5 else 0) := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, q0, mul_ite,
    q67, q9, q10, Nat.add_assoc]

theorem q109 (m : SeedRow → ℕ) (g : Fin 3) :
    ∑ r : SeedRow, m r * q0 r (.inl (g, 0)) =
      q2 (q67 m g) + q3 (q67 m g) 0 + q1 (q67 m g) 0 + 5*q9 m g 0 := by
  rw [q100, q96]
  simp [Fin.sum_univ_two, q15, Nat.mul_comm]

theorem q110 (m : SeedRow → ℕ) (g : Fin 3) :
    ∑ r : SeedRow, m r * q0 r (.inl (g, 1)) =
      q2 (q67 m g) + q3 (q67 m g) 1 + q1 (q67 m g) 1 +
        q9 m g 0 + 5*q9 m g 1 := by
  rw [q100, q97]
  simp [Fin.sum_univ_two, q15, Nat.mul_comm, Nat.add_assoc]

theorem q111 (m : SeedRow → ℕ) (g : Fin 3) :
    ∑ r : SeedRow, m r * q0 r (.inl (g, 2)) =
      q2 (q67 m g) + q3 (q67 m g) 2 + q1 (q67 m g) 2 + q9 m g 1 := by
  rw [q100, q98]
  simp [Fin.sum_univ_two, q15]

theorem q112 (m : SeedRow → ℕ) (g : Fin 3) :
    ∑ r : SeedRow, m r * q0 r (.inl (g, 3)) =
      4*q2 (q67 m g) + q1 (q67 m g) 0 + q1 (q67 m g) 1 + q1 (q67 m g) 2 +
        q29 (q67 m g) + 5*(q10 m+q9 m g 0+q9 m g 1) := by
  rw [q100, q99]
  simp [Fin.sum_univ_two, q15]
  omega

theorem q114 (m : SeedRow → ℕ) (g : Fin 2) :
    ∑ r : SeedRow, m r * q0 r (.inr (.inl g)) =
      fc m g + 5*q10 m + 3*sc m (up g) + 2*ec m g := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, q0, mul_ite, mul_zero,
    mul_one, Finset.sum_const_zero, zero_add, Fintype.sum_unique]
  simp only [q68]
  simp [Fin.sum_univ_succ, fc, sc, ec, q23, q9, q55, q10]
  omega

theorem q115 (m : SeedRow → ℕ) :
    ∑ r : SeedRow, m r * q0 r (.inr (.inr ())) =
      q10 m + ec m 0 + ec m 1 + sc m 0 + sc m 1 + sc m 2 := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, q0, Fin.sum_univ_succ,
    sc, ec, q9, q55, q10]
  omega

theorem q105 (m : SeedRow → ℕ) (h : ∀ r, m r ≤ 1) (g : Fin 2) : ec m g ≤ 2 := by
  have h₀ := h (.inr (.inr (.inr (.inl (g, 0)))))
  have h₁ := h (.inr (.inr (.inr (.inl (g, 1)))))
  unfold ec q55
  omega

theorem q87 (m : SeedRow → ℕ) (h : ∀ r, m r ≤ 1) (g : Fin 3) : sc m g ≤ 2 := by
  have h₀ := h (.inr (.inr (.inl (g, 0))))
  have h₁ := h (.inr (.inr (.inl (g, 1))))
  unfold sc q9
  omega

theorem q106 (m : SeedRow → ℕ) (h : ∀ r, m r ≤ 1) (g : Fin 2) : fc m g ≤ 4 := by
  have h₀ := h (.inr (.inl (g, 0)))
  have h₁ := h (.inr (.inl (g, 1)))
  have h₂ := h (.inr (.inl (g, 2)))
  have h₃ := h (.inr (.inl (g, 3)))
  unfold fc q23
  omega

theorem q78 (m : SeedRow → ℕ) (hb : ∀ r, m r ≤ 1)
    (hz : ∀ j : SeedCol, 6 ∣ ∑ r : SeedRow, m r * q0 r j) :
    ∀ r, m r = 0 := by
  have hp (j : SeedCol) := Nat.dvd_iff_mod_eq_zero.mp (hz j)
  have hc : q10 m ≤ 1 := hb _
  have hs (i : Fin 3) (j : Fin 2) : q9 m i j ≤ 1 := hb _
  have hw (i : Fin 3) :
      q10 m + q9 m i 0 + q9 m i 1 ≠ 2 ∧
      (q10 m + q9 m i 0 + q9 m i 1 = 0 → ∀ r, q67 m i r = 0) := by
    apply q108 (q67 m i) (fun r => hb (.inl (i,r))) (q10 m) (q9 m i 0) (q9 m i 1)
      hc (hs i 0) (hs i 1)
    · rw [← q109]; exact hp _
    · rw [← q110]; exact hp _
    · rw [← q111]; exact hp _
    · rw [← q112]; exact hp _
  have hw' (i : Fin 3) : q10 m + sc m i ≠ 2 := by
    have hh := (hw i).1
    unfold sc
    omega
  have F0 := hp (.inr (.inl 0))
  have F1 := hp (.inr (.inl 1))
  have U := hp (.inr (.inr ()))
  rw [q114] at F0 F1
  change (fc m 0 + 5*q10 m + 3*sc m 0 + 2*ec m 0) % 6 = 0 at F0
  change (fc m 1 + 5*q10 m + 3*sc m 1 + 2*ec m 1) % 6 = 0 at F1
  rw [q115] at U
  have total := q53 (q10 m) (ec m 0) (ec m 1)
    (sc m 0) (sc m 1) (sc m 2) (fc m 0) (fc m 1)
    hc (q105 m hb 0) (q105 m hb 1) (q87 m hb 0) (q87 m hb 1) (q87 m hb 2)
    (q106 m hb 0) (q106 m hb 1) (hw' _) (hw' _) (hw' _) F0 F1 U
  clear F0 F1 U
  have cz : q10 m = 0 := by omega
  have sz₀ : sc m 0 = 0 := by omega
  have sz₁ : sc m 1 = 0 := by omega
  have sz₂ : sc m 2 = 0 := by omega
  have sz (i : Fin 3) : sc m i = 0 := by
    fin_cases i <;> first | exact sz₀ | exact sz₁ | exact sz₂
  have ez₀ : ec m 0 = 0 := by omega
  have ez₁ : ec m 1 = 0 := by omega
  have ez (i : Fin 2) : ec m i = 0 := by
    fin_cases i <;> first | exact ez₀ | exact ez₁
  have fz₀ : fc m 0 = 0 := by omega
  have fz₁ : fc m 1 = 0 := by omega
  have fz (i : Fin 2) : fc m i = 0 := by
    fin_cases i <;> first | exact fz₀ | exact fz₁
  intro r
  rcases r with ⟨g,w⟩ | (⟨g,l⟩ | (⟨g,l⟩ | (⟨g,l⟩ | ⟨⟩)))
  · have hh := sz g
    unfold sc at hh
    exact (hw g).2 (by omega) w
  · have hh := fz g
    unfold fc at hh
    fin_cases l <;> first
    | (change q23 m g 0 = 0; omega)
    | (change q23 m g 1 = 0; omega)
    | (change q23 m g 2 = 0; omega)
    | (change q23 m g 3 = 0; omega)
  · have hh := sz g
    unfold sc at hh
    fin_cases l <;> first
    | (change q9 m g 0 = 0; omega)
    | (change q9 m g 1 = 0; omega)
  · have hh := ez g
    unfold ec at hh
    fin_cases l <;> first
    | (change q55 m g 0 = 0; omega)
    | (change q55 m g 1 = 0; omega)
  · exact cz

theorem q79 (r : SeedRow) : ∑ j, q0 r j ≤ 26 := by
  rcases r with ⟨g,w⟩ | (⟨g,_⟩ | (⟨g,l⟩ | (⟨g,_⟩ | ⟨⟩)))
  · have hw (t : Fin 4) : q17 w t ≤ 4 := by
      rcases w with ⟨i,p⟩ | p <;> simp only [q17] <;> split <;> split <;> decide
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, q0, Finset.sum_const_zero,
      add_zero, q22]
    have h₀ := hw 0
    have h₁ := hw 1
    have h₂ := hw 2
    have h₃ := hw 3
    simp [Fin.sum_univ_succ]
    omega
  · simp [Fintype.sum_sum_type, q0]
  · have hl : l = 0 ∨ l = 1 := by
      fin_cases l
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hL : (∑ t : Fin 4, q15 l t) ≤ 11 := by
      rcases hl with rfl | rfl <;> decide
    have hF : (∑ j : Fin 2, if g = up j then 3 else 0) ≤ 6 := by
      rw [Fin.sum_univ_two]
      split <;> split <;> decide
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, q0, Fintype.sum_unique, q22]
    omega
  · simp [Fintype.sum_sum_type, q0]
  · simp [Fintype.sum_sum_type, Fintype.sum_prod_type, q0, Fin.sum_univ_succ]

abbrev AllRows := Fin 6 × SeedRow
abbrev AllCols := (Fin 6 × SeedCol) ⊕ Unit

def q6 (r : AllRows) (c : AllCols) : ℕ :=
  match c with
  | .inl (g,j) => if g = r.1 then q0 r.2 j else 0
  | .inr _ => 26 - ∑ j, q0 r.2 j

theorem q88 (r : AllRows) : ∑ c, q6 r c = 26 := by
  rw [Fintype.sum_sum_type]
  have hl : (∑ p : Fin 6 × SeedCol, q6 r (.inl p)) = ∑ j : SeedCol, q0 r.2 j := by
    rw [Fintype.sum_prod_type]
    simp only [q6]
    exact q68 r.1 (fun _ j => q0 r.2 j)
  have hr : (∑ u : Unit, q6 r (.inr u)) = 26 - ∑ j : SeedCol, q0 r.2 j := by
    simp only [Fintype.sum_unique, q6]
  rw [hl, hr]
  exact Nat.add_sub_of_le (q79 _)

theorem q89 (m : AllRows → ℕ) (g : Fin 6) (j : SeedCol) :
    ∑ r, m r * q6 r (.inl (g,j)) = ∑ r : SeedRow, m (g,r) * q0 r j := by
  simp only [Fintype.sum_prod_type, q6, mul_ite, mul_zero, q22]

theorem q90 (m : AllRows → ℕ) (hb : ∀ r, m r ≤ 1)
    (hz : ∀ j : AllCols, 6 ∣ ∑ r : AllRows, m r * q6 r j) :
    ∀ r, m r = 0 := by
  intro r
  apply q78 (fun p => m (r.1,p)) (fun p => hb (r.1,p)) _ r.2
  intro c
  rw [← q89]
  exact hz (.inl (r.1,c))

noncomputable def q30 : AllRows ≃ Fin 456 :=
  Fintype.equivFinOfCardEq (by simp [AllRows, q83])

noncomputable def q31 : AllCols ≃ Fin 91 :=
  Fintype.equivFinOfCardEq (by simp [AllCols, q84])

noncomputable def finalEntry (r : Fin 456) (c : Fin 91) : ℕ :=
  q6 (q30.symm r) (q31.symm c)

theorem final_mass (r : Fin 456) : ∑ c, finalEntry r c = 26 := by
  change ∑ c, (q6 (q30.symm r)) (q31.symm c) = 26
  rw [q31.symm.sum_comp]
  exact q88 _

theorem final_zero (s : Finset (Fin 456))
    (hz : ∀ c : Fin 91, 6 ∣ ∑ r ∈ s, finalEntry r c) : s = ∅ := by
  classical
  let m (r : AllRows) : ℕ := if q30 r ∈ s then 1 else 0
  have hb (r) : m r ≤ 1 := by
    unfold m
    split <;> omega
  have hbig (c : AllCols) : 6 ∣ ∑ r : AllRows, m r * q6 r c := by
    let f (i : Fin 456) : ℕ := if i ∈ s then finalEntry i (q31 c) else 0
    have heq : (∑ r : AllRows, m r * q6 r c) = ∑ i, f i := by
      apply Fintype.sum_equiv q30
      intro r
      simp [m, f, finalEntry, ite_mul]
    have hfilter : (Finset.univ.filter (fun i : Fin 456 => i ∈ s)) = s := by
      ext i
      simp
    rw [heq]
    unfold f
    rw [← Finset.sum_filter, hfilter]
    exact hz (q31 c)
  have hall := q90 m hb hbig
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have he := hall (q30.symm i)
  simp [m, hi] at he


end C6Seed469713

open scoped BigOperators

namespace SixReg

structure Net (V E : Type) where
  src : E → V
  dst : E → V
  loopfree : ∀ e, src e ≠ dst e
  simple : ∀ e f, (src e = src f ∧ dst e = dst f) ∨
    (src e = dst f ∧ dst e = src f) → e = f

section Network
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : Net V E)

def q107 (e : E) (x y : V) : Prop :=
  (G.src e = x ∧ G.dst e = y) ∨ (G.src e = y ∧ G.dst e = x)

noncomputable def q11 (w : E → ℕ) (x y : V) : ℕ :=
  ∑ e, if (G.src e = x ∧ G.dst e = y) ∨ (G.src e = y ∧ G.dst e = x)
    then w e else 0

def q12 (M : V → V → ℕ) (x : V) : ℕ := ∑ y, M x y

omit [Fintype V] in
lemma q42 (w : E → ℕ) (x y : V) : q11 G w x y = q11 G w y x := by
  simp only [q11, or_comm]

omit [Fintype V] in
lemma q91 (w : E → ℕ) (x : V) : q11 G w x x = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  have h : ¬ (G.src e = x ∧ G.dst e = x) := fun h => G.loopfree e (h.1.trans h.2.symm)
  simp [h]

omit [Fintype V] in
lemma q56 (w : E → ℕ) (e : E) : q11 G w (G.src e) (G.dst e) = w e := by
  classical
  unfold q11
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ e)]
  · simp
  · intro f _ hfe
    exact if_neg (fun h => hfe (G.simple f e h))

omit [Fintype V] in
lemma q69 (w : E → ℕ) (x y : V) (h : ¬ ∃ e, q107 G e x y) :
    q11 G w x y = 0 := by
  unfold q11
  apply Finset.sum_eq_zero
  intro e _
  exact if_neg (fun he => h ⟨e, he⟩)

omit [Fintype V] in
lemma q92 (u w : E → ℕ) (h : ∀ e, u e ≤ w e) (x y : V) :
    q11 G u x y ≤ q11 G w x y := by
  apply Finset.sum_le_sum
  intro e _
  split <;> simp [h]

omit [Fintype V] in
lemma q63 (w : E → ℕ) (m : V → V → ℕ)
    (hs : ∀ x y, m x y = m y x) (hl : ∀ x y, m x y ≤ q11 G w x y) :
    ∃ u : E → ℕ, (∀ e, u e ≤ w e) ∧ m = q11 G u := by
  classical
  let u : E → ℕ := fun e => m (G.src e) (G.dst e)
  refine ⟨u, ?_, ?_⟩
  · intro e
    simpa [u, q56] using hl (G.src e) (G.dst e)
  · funext x y
    by_cases h : ∃ e, q107 G e x y
    · obtain ⟨e, he⟩ := h
      rcases he with he | he
      · rw [← he.1, ← he.2, q56]
      · rw [← he.2, ← he.1, q42 G u, q56, hs]
    · have hh := hl x y
      rw [q69 G w x y h] at hh
      rw [q69 G u x y h]
      exact Nat.eq_zero_of_le_zero hh

omit [Fintype V] [Fintype E] in
lemma q54 (w : E → ℕ) (e : E) (x y : V) :
    (if (G.src e = x ∧ G.dst e = y) ∨ (G.src e = y ∧ G.dst e = x)
      then w e else 0) =
    (if G.src e = x ∧ G.dst e = y then w e else 0) +
    (if G.src e = y ∧ G.dst e = x then w e else 0) := by
  by_cases ha : G.src e = x ∧ G.dst e = y
  · have hb : ¬ (G.src e = y ∧ G.dst e = x) :=
      fun h => G.loopfree e (ha.1.trans h.2.symm)
    rw [if_pos (Or.inl ha), if_pos ha, if_neg hb, add_zero]
  · simp [ha]

lemma q43 (w : E → ℕ) (x : V) :
    q12 (q11 G w) x = ∑ e, ((if G.src e = x then w e else 0) +
      (if G.dst e = x then w e else 0)) := by
  classical
  unfold q12 q11
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp_rw [q54 G w e x]
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases h : G.src e = x
    · simp only [h, true_and, if_true, Fintype.sum_ite_eq]
    · simp [h]
  · by_cases h : G.dst e = x
    · simp only [h, and_true, if_true, Fintype.sum_ite_eq]
    · simp [h]

lemma q39 (w : E → ℕ) (P : V → Prop) [DecidablePred P] :
    (∑ x, if P x then q12 (q11 G w) x else 0) =
      ∑ e, ((if P (G.src e) then w e else 0) +
        (if P (G.dst e) then w e else 0)) := by
  classical
  simp_rw [q43 G]
  calc
    _ = ∑ x, ∑ e, ((if P x ∧ G.src e = x then w e else 0) +
          (if P x ∧ G.dst e = x then w e else 0)) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : P x <;> simp [h]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single_of_mem (G.src e) (Finset.mem_univ _)]
        · simp
        · intro x _ hx
          exact if_neg (fun h => hx h.2.symm)
      · rw [Finset.sum_eq_single_of_mem (G.dst e) (Finset.mem_univ _)]
        · simp
        · intro x _ hx
          exact if_neg (fun h => hx h.2.symm)

lemma q101 (w : E → ℕ) :
    (∑ x, q12 (q11 G w) x) = 2 * ∑ e, w e := by
  have h := q39 G w (fun _ => True)
  simp only [if_true, Finset.sum_add_distrib] at h
  simpa only [two_mul] using h

lemma q44 (w u : E → ℕ) (hu : ∀ e, u e ≤ w e) {x : V}
    (heq : q12 (q11 G u) x = q12 (q11 G w) x) :
    ∀ y, q11 G u x y = q11 G w x y := by
  intro y
  apply le_antisymm (q92 G u w hu x y)
  by_contra hn
  have hlt : q11 G u x y < q11 G w x y := Nat.lt_of_not_ge hn
  have H := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
    (fun z _ => q92 G u w hu x z) ⟨y, Finset.mem_univ y, hlt⟩
  exact (Nat.ne_of_lt H) heq

lemma q7 (u : E → ℕ) {x : V} {e : E}
    (h : G.src e = x ∨ G.dst e = x) (hp : 0 < u e) :
    0 < q12 (q11 G u) x := by
  rw [q43]
  have hh := Finset.single_le_sum
    (fun f (_ : f ∈ (Finset.univ : Finset E)) => Nat.zero_le
      ((if G.src f = x then u f else 0) + (if G.dst f = x then u f else 0)))
    (Finset.mem_univ e)
  rcases h with h | h
  · simp only [h, if_true] at hh
    omega
  · simp only [h, if_true] at hh
    omega

lemma q13 (w u : E → ℕ) (hu : ∀ e, u e ≤ w e)
    {x : V} {e : E} (h : G.src e = x ∨ G.dst e = x)
    (heq : q12 (q11 G u) x = q12 (q11 G w) x) : u e = w e := by
  rcases h with h | h
  · simpa only [← h, q56] using q44 G w u hu heq (G.dst e)
  · have hh := q44 G w u hu heq (G.src e)
    rw [← h] at hh
    simpa only [q42 G u (G.dst e) (G.src e),
      q42 G w (G.dst e) (G.src e), q56] using hh
end Network

end SixReg


open scoped BigOperators

namespace SixReg

abbrev q32 (k : ℕ) := (Fin k × Fin 4) ⊕ Fin 2
abbrev q5 (N k : ℕ) := N * (4*k+2)
abbrev q4 (N R k : ℕ) :=
  (Fin N × Fin k) ⊕ ((Fin R × Fin (q5 N k + 1)) ⊕ (Fin R × Fin (q5 N k)))
abbrev q16 (N R k : ℕ) :=
  (Fin N × Fin (k-1)) ⊕ ((Fin R × Fin (q5 N k) × Fin 2) ⊕ (Fin N × q32 k))

def tv {N R k} (i : Fin N) (x : Fin k) : q4 N R k := .inl (i,x)
def hv {N R k} (j : Fin R) (x : Fin (q5 N k+1)) : q4 N R k := .inr (.inl (j,x))
def rv {N R k} (j : Fin R) (x : Fin (q5 N k)) : q4 N R k := .inr (.inr (j,x))

def q57 {N R k} (i : Fin N) (a : Fin (k-1)) : q16 N R k := .inl (i,a)
def q14 {N R k} (j : Fin R) (a : Fin (q5 N k)) (b : Fin 2) : q16 N R k :=
  .inr (.inl (j,a,b))
def q25 {N R k} (i : Fin N) (p : q32 k) : q16 N R k := .inr (.inr (i,p))

def first {k : ℕ} (hk : 0 < k) : Fin k := ⟨0,hk⟩
def q80 {k : ℕ} (hk : 0 < k) : Fin k := ⟨k-1,by omega⟩
def q19 {k : ℕ} (a : Fin (k-1)) : Fin k := ⟨a.val,by have := a.isLt; omega⟩
def q24 {k : ℕ} (a : Fin (k-1)) : Fin k := ⟨a.val+1,by have := a.isLt; omega⟩
def q8 {C : ℕ} (a : Fin C) (b : Fin 2) : Fin (C+1) :=
  ⟨a.val+b.val,by have := a.isLt; have := b.isLt; omega⟩

@[simp] lemma first_val {k} (hk : 0 < k) : (first hk).val = 0 := rfl
@[simp] lemma q93 {k} (hk : 0 < k) : (q80 hk).val = k-1 := rfl
@[simp] lemma q58 {k} (a : Fin (k-1)) : (q19 a).val = a.val := rfl
@[simp] lemma q73 {k} (a : Fin (k-1)) : (q24 a).val = a.val+1 := rfl
@[simp] lemma q27 {C} (a : Fin C) (b : Fin 2) :
    (q8 a b).val = a.val + b.val := rfl

def q74 {k : ℕ} (hk : 0 < k) : q32 k → Fin k
  | .inl (x,_) => x
  | .inr b => if b.val = 0 then first hk else q80 hk

noncomputable def q70 (N k : ℕ) : (Fin N × q32 k) ≃ Fin (q5 N k) :=
  Fintype.equivFinOfCardEq (by simp [q32,q5,Nat.mul_comm])

noncomputable def q61 {N R k : ℕ} (v : Fin N → Fin R → ℕ)
    (hp : ∀ i, ∑ j, v i j = 4*k+2) (i : Fin N) :
    q32 k ≃ (Σ j : Fin R, Fin (v i j)) :=
  Fintype.equivOfCardEq (by simpa [q32,Fintype.card_sigma,Nat.mul_comm] using (hp i).symm)

noncomputable def q81 {N R k : ℕ} (v : Fin N → Fin R → ℕ)
    (hp : ∀ i, ∑ j, v i j = 4*k+2) (i : Fin N) (p : q32 k) : Fin R :=
  (q61 v hp i p).1

noncomputable def q40 {N R k : ℕ} (hk : 0 < k) : q16 N R k → q4 N R k
  | .inl (i,a) => tv i (q19 a)
  | .inr (.inl (j,a,b)) => hv j (q8 a b)
  | .inr (.inr (i,p)) => tv i (q74 hk p)

noncomputable def q41 {N R k : ℕ} (v : Fin N → Fin R → ℕ)
    (hp : ∀ i, ∑ j, v i j = 4*k+2) : q16 N R k → q4 N R k
  | .inl (i,a) => tv i (q24 a)
  | .inr (.inl (j,a,_)) => rv j a
  | .inr (.inr (i,p)) => hv (q81 v hp i p) ((q70 N k (i,p)).castSucc)

def q48 {N R k : ℕ} : q16 N R k → ℕ
  | .inr (.inl _) => 5
  | _ => 1

lemma q113 {N R k} (hk : 0 < k) (v : Fin N → Fin R → ℕ)
    (hp : ∀ i, ∑ j, v i j = 4*k+2) (e : q16 N R k) :
    q40 hk e ≠ q41 v hp e := by
  rcases e with ⟨i,a⟩ | (⟨j,r,b⟩ | ⟨i,p⟩)
  · simp [q40,q41,tv,Fin.ext_iff]
  · simp [q40,q41,hv,rv]
  · simp [q40,q41,tv,hv]

lemma q102 {N R k} (hk : 0 < k) (v : Fin N → Fin R → ℕ)
    (hp : ∀ i, ∑ j, v i j = 4*k+2) (e f : q16 N R k)
    (h : (q40 hk e = q40 hk f ∧ q41 v hp e = q41 v hp f) ∨
      (q40 hk e = q41 v hp f ∧ q41 v hp e = q40 hk f)) : e = f := by
  rcases e with ⟨i,a⟩ | (⟨j,r,b⟩ | ⟨i,p⟩) <;>
    rcases f with ⟨i',a'⟩ | (⟨j',r',b'⟩ | ⟨i',p'⟩) <;>
    simp only [q40,q41,tv,hv,rv,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,
      Sum.inr_ne_inl,Prod.mk.injEq, false_and, and_false, or_false] at h ⊢
  · rcases h with h | h
    · have ha : a.val = a'.val := congrArg (fun x : Fin k => x.val) h.1.2
      exact ⟨h.1.1,Fin.ext ha⟩
    · have h1 := congrArg (fun x : Fin k => x.val) h.1.2
      have h2 := congrArg (fun x : Fin k => x.val) h.2.2
      simp only [q58, q73] at h1 h2
      omega
  · refine ⟨h.1.1,h.2.2,Fin.ext ?_⟩
    have hh := congrArg (fun x : Fin (q5 N k+1) => x.val) h.1.2
    simp only [q27,h.2.2] at hh
    omega
  · have hs := congrArg (fun x : Fin (q5 N k+1) => x.val) h.2.2
    have hh : q70 N k (i,p) = q70 N k (i',p') := Fin.ext hs
    exact Prod.mk.inj ((q70 N k).injective hh)

noncomputable def q20 {N R k} (hk : 0 < k) (v : Fin N → Fin R → ℕ)
    (hp : ∀ i, ∑ j, v i j = 4*k+2) : Net (q4 N R k) (q16 N R k) :=
  ⟨q40 hk,q41 v hp,q113 hk v hp,fun e f => q102 hk v hp e f⟩

lemma q71 (N R k : ℕ) :
    Fintype.card (q4 N R k) = N*k + R*(q5 N k+1) + R*q5 N k := by
  simp [q4, Nat.add_assoc]

lemma q103 (N R k : ℕ) :
    (∑ e : q16 N R k, q48 e) =
      N*(k-1) + R*(q5 N k)*2*5 + N*(4*k+2) := by
  simp [q16,q48,Fintype.sum_sum_type,q32,
    Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc,Nat.add_assoc]

lemma q64 {N R k : ℕ} (hk : 0 < k) (v : Fin N → Fin R → ℕ)
    (hp : ∀ i, ∑ j, v i j = 4*k+2) (hD : 5*R < N) :
    10 * Fintype.card (q4 N R k) <
      ∑ x, q12 (q11 (q20 hk v hp) q48) x := by
  rw [q101, q103, q71]
  have hnk : N * (k - 1) + N = N*k := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  have hport : N*(4*k+2) = 4*(N*k) + 2*N := by
    simp [Nat.mul_add,Nat.mul_comm,Nat.mul_assoc]
  have hr : R*(q5 N k+1) = R*q5 N k + R := by simp [Nat.mul_add]
  rw [hport, hr]
  omega

end SixReg


open scoped BigOperators

namespace SixReg

section SumHelpers
variable {α β : Type} [Fintype α] [DecidableEq α]

lemma q65 {n : ℕ} (x : ℕ) :
    (∑ y : Fin n, if y.val = x then (1 : ℕ) else 0) = if x < n then 1 else 0 := by
  by_cases hx : x < n
  · rw [if_pos hx, Finset.sum_eq_single_of_mem ⟨x,hx⟩ (Finset.mem_univ _)]
    · simp
    · intro y _ hy
      exact if_neg (fun h => hy (Fin.ext h))
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro y _
    by_cases he : y.val = x
    · exact False.elim (hx (by simpa only [he] using y.isLt))
    · exact if_neg he

omit [DecidableEq α] in
lemma q21 (f : α → β) (hi : Function.Injective f) [DecidableEq β]
    (Q : α → Prop) [DecidablePred Q] (y : β) (k : ℕ) :
    (∑ a, if f a = y ∧ Q a then k else 0) ≤ k := by
  classical
  by_cases h : ∃ a, f a = y
  · obtain ⟨a,ha⟩ := h
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · by_cases hQ : Q a <;> simp [ha,hQ]
    · intro b _ hab
      exact if_neg (fun h => hab (hi (h.1.trans ha.symm)))
  · have hzero : (∑ a, if f a = y ∧ Q a then k else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      exact if_neg (fun ha => h ⟨a,ha.1⟩)
    exact hzero.le.trans (Nat.zero_le _)
end SumHelpers

lemma q62 {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    (i : α) (f : α → β → ℕ) :
    (∑ a, ∑ b, if a=i then f a b else 0) = ∑ b, f i b := by
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro a _ ha
    simp [ha]

lemma q51 {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ]
    (i : α) (f : α → β → γ → ℕ) :
    (∑ a, ∑ b, ∑ c, if a=i then f a b c else 0) = ∑ b, ∑ c, f i b c := by
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro a _ ha
    simp [ha]

section Degrees
variable {N R k : ℕ} (hk : 0 < k) (v : Fin N → Fin R → ℕ)
variable (hP : ∀ i, ∑ j, v i j = 4*k+2)

lemma q94 (x : Fin k) :
    (∑ p : q32 k, if q74 hk p = x then (1 : ℕ) else 0) =
      4 + (if first hk = x then 1 else 0) + (if q80 hk = x then 1 else 0) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_two]
  have H : (∑ a : Fin k, ∑ _ : Fin 4, if a=x then (1 : ℕ) else 0) = 4 := by
    rw [Finset.sum_comm]
    simp
  change (∑ a : Fin k, ∑ _ : Fin 4, if a=x then (1 : ℕ) else 0) +
    ((if first hk=x then 1 else 0) + (if q80 hk=x then 1 else 0)) = _
  rw [H, Nat.add_assoc]

lemma q60 (x : Fin k) :
    (∑ a : Fin (k-1), if q19 a=x then (1 : ℕ) else 0) =
      if q80 hk=x then 0 else 1 := by
  simp only [Fin.ext_iff,q58,q93,q65]
  have hx := x.isLt
  split <;> split <;> omega

lemma q59 (x : Fin k) :
    (∑ a : Fin (k-1), if q24 a=x then (1 : ℕ) else 0) =
      if first hk=x then 0 else 1 := by
  have hx := x.isLt
  by_cases h : x.val=0
  · have hh : first hk=x := Fin.ext h.symm
    rw [if_pos hh]
    apply Finset.sum_eq_zero
    intro a _
    exact if_neg (fun ha => by have hh := congrArg Fin.val ha; simp at hh; omega)
  · have hh : first hk≠x := fun he => h (congrArg Fin.val he).symm
    rw [if_neg hh]
    let b : Fin (k-1) := ⟨x.val-1,by omega⟩
    have hb : q24 b=x := Fin.ext (by simp [b]; omega)
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    · simp [hb]
    · intro a _ hab
      exact if_neg (fun ha => hab (Fin.ext (by
        have hs := congrArg Fin.val ha
        simp [b] at hs ⊢
        omega)))

lemma q66 (u : q16 N R k → ℕ) (i : Fin N) (x : Fin k) :
    q12 (q11 (q20 hk v hP) u) (tv i x) =
       (∑ a : Fin (k-1), if q19 a=x then u (q57 i a) else 0) +
       (∑ a : Fin (k-1), if q24 a=x then u (q57 i a) else 0) +
       ∑ p : q32 k, if q74 hk p=x then u (q25 i p) else 0 := by
  classical
  rw [q43]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,q20,q40,q41,tv,hv,rv,
    Sum.inl.injEq,Sum.inr_ne_inl,Prod.mk.injEq,
    if_false, zero_add, add_zero, Finset.sum_const_zero, Finset.sum_add_distrib]
  simp only [ite_and, q57,q25]
  simp only [q62 i, q51 i] <;> ac_rfl

lemma q45 (i : Fin N) (x : Fin k) : q12 (q11 (q20 hk v hP) q48) (tv i x) = 6 := by
  rw [q66]
  simp only [q57,q25,q48,q60 hk,q59 hk,q94 hk]
  by_cases h₁ : first hk=x <;> by_cases h₂ : q80 hk=x <;> simp [h₁,h₂]

lemma q37 (u : q16 N R k → ℕ) (j : Fin R) (x : Fin (q5 N k)) :
    q12 (q11 (q20 hk v hP) u) (rv j x) = ∑ b : Fin 2, u (q14 j x b) := by
  classical
  rw [q43]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,q20,q40,q41,tv,hv,rv,
    Sum.inr.injEq,Sum.inl_ne_inr,Prod.mk.injEq,
    if_false, zero_add, add_zero, Finset.sum_const_zero]
  simp only [ite_and, q14]
  rw [q51 j, q62 x]

lemma q46 (u : q16 N R k → ℕ) (j : Fin R) (x : Fin (q5 N k + 1)) :
    q12 (q11 (q20 hk v hP) u) (hv j x) =
       (∑ a : Fin (q5 N k), ∑ b : Fin 2,
           if q8 a b=x then u (q14 j a b) else 0) +
       ∑ p : Fin N × q32 k,
         if (q81 v hP p.1 p.2 = j ∧ (q70 N k p).castSucc = x)
         then u (q25 p.1 p.2) else 0 := by
  classical
  rw [q43]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,q20,q40,q41,tv,hv,rv,
    Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,Prod.mk.injEq,
    if_false, zero_add, add_zero, Finset.sum_const_zero]
  simp only [ite_and, q14,q25]
  rw [q51 j]

lemma q72 : ∀ x : q4 N R k, q12 (q11 (q20 hk v hP) q48) x ≤ 11 := by
  intro x
  rcases x with ⟨i,x⟩ | (⟨j,x⟩ | ⟨j,x⟩)
  · change q12 (q11 (q20 hk v hP) q48) (tv i x) ≤ 11
    rw [q45]
    decide
  · change q12 (q11 (q20 hk v hP) q48) (hv j x) ≤ 11
    rw [q46]
    have H : ∀ b : Fin 2,
        (∑ a : Fin (q5 N k), if q8 a b=x then (5 : ℕ) else 0) ≤ 5 := by
      intro b
      have hh : Function.Injective (fun a : Fin (q5 N k) => q8 a b) :=
        fun a a' h => Fin.ext (by
          have h' := congrArg Fin.val h
          simp only [q27] at h'
          omega)
      simpa using q21 (fun a => q8 a b) hh (fun _ => True) x 5
    have HP : (∑ p : Fin N × q32 k,
        if (q81 v hP p.1 p.2 = j ∧ (q70 N k p).castSucc = x) then (1 : ℕ) else 0) ≤ 1 := by
      classical
      have hinj : Function.Injective (fun p : Fin N × q32 k => (q70 N k p).castSucc) := by
        intro a b he
        apply (q70 N k).injective
        exact Fin.ext (congrArg (fun q : Fin (q5 N k+1) => q.val) he)
      simpa only [and_comm] using
        q21 _ hinj (fun p => q81 v hP p.1 p.2 = j) x 1
    simp only [q14,q25,q48]
    have hh : (∑ a : Fin (q5 N k), ∑ b : Fin 2,
        if q8 a b=x then (5 : ℕ) else 0) ≤ 10 := by
      rw [Finset.sum_comm,Fin.sum_univ_two]
      exact Nat.add_le_add (H 0) (H 1)
    omega
  · change q12 (q11 (q20 hk v hP) q48) (rv j x) ≤ 11
    rw [q37]
    simp [q14,q48]

end Degrees
end SixReg


open scoped BigOperators

namespace SixReg

section Select
variable {N R k : ℕ} (hk : 0 < k) (v : Fin N → Fin R → ℕ)
variable (hP : ∀ i, ∑ j, v i j = 4*k+2)

noncomputable def q28 (u : q16 N R k → ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun i => q12 (q11 (q20 hk v hP) u) (tv i (first hk)) = 6)

lemma q82 (u : q16 N R k → ℕ) (hu : ∀ e, u e ≤ q48 e)
    (hd : ∀ x, q12 (q11 (q20 hk v hP) u) x = 0 ∨ q12 (q11 (q20 hk v hP) u) x = 6)
    (i : Fin N) (a : Fin (k-1)) :
    q12 (q11 (q20 hk v hP) u) (tv i (q19 a)) = 6 ↔
    q12 (q11 (q20 hk v hP) u) (tv i (q24 a)) = 6 := by
  let G := q20 hk v hP
  let b : q16 N R k := q57 i a
  have hsrc : G.src b = tv i (q19 a) := rfl
  have hdst : G.dst b = tv i (q24 a) := rfl
  constructor
  · intro h
    have h' : q12 (q11 G u) (tv i (q19 a)) = q12 (q11 G q48) (tv i (q19 a)) :=
      h.trans (q45 hk v hP i (q19 a)).symm
    have hb : u b = 1 := q13 G q48 u hu (Or.inl hsrc) h'
    have hpos := q7 G u (Or.inr hdst) (by omega : 0 < u b)
    exact (hd _).resolve_left (Nat.ne_of_gt hpos)
  · intro h
    have h' : q12 (q11 G u) (tv i (q24 a)) = q12 (q11 G q48) (tv i (q24 a)) :=
      h.trans (q45 hk v hP i (q24 a)).symm
    have hb : u b = 1 := q13 G q48 u hu (Or.inr hdst) h'
    have hpos := q7 G u (Or.inl hsrc) (by omega : 0 < u b)
    exact (hd _).resolve_left (Nat.ne_of_gt hpos)

lemma q18 (u : q16 N R k → ℕ) (hu : ∀ e, u e ≤ q48 e)
    (hd : ∀ x, q12 (q11 (q20 hk v hP) u) x = 0 ∨ q12 (q11 (q20 hk v hP) u) x = 6)
    (i : Fin N) (x : Fin k) :
    q12 (q11 (q20 hk v hP) u) (tv i x) = 6 ↔ i ∈ q28 hk v hP u := by
  classical
  have A : ∀ t (ht : t < k),
      q12 (q11 (q20 hk v hP) u) (tv i ⟨t,ht⟩) = 6 ↔
        q12 (q11 (q20 hk v hP) u) (tv i (first hk)) = 6 := by
    intro t
    induction t with
    | zero =>
      intro ht
      rfl
    | succ t ih =>
      intro ht
      let a : Fin (k-1) := ⟨t,by omega⟩
      exact (q82 hk v hP u hu hd i a).symm.trans (ih (by omega))
  have H := A x.val x.isLt
  simpa [q28] using H

lemma q38 (u : q16 N R k → ℕ) (hu : ∀ e, u e ≤ q48 e)
    (hd : ∀ x, q12 (q11 (q20 hk v hP) u) x = 0 ∨ q12 (q11 (q20 hk v hP) u) x = 6)
    (i : Fin N) (p : q32 k) :
    u (q25 i p) = if i ∈ q28 hk v hP u then 1 else 0 := by
  classical
  let G := q20 hk v hP
  let x : q4 N R k := tv i (q74 hk p)
  let b : q16 N R k := q25 i p
  have hsrc : G.src b = x := rfl
  by_cases h : i ∈ q28 hk v hP u
  · rw [if_pos h]
    have heq : q12 (q11 G u) x = q12 (q11 G q48) x :=
      ((q18 hk v hP u hu hd i (q74 hk p)).mpr h).trans
        (q45 hk v hP i (q74 hk p)).symm
    exact q13 G q48 u hu (Or.inl hsrc) heq
  · rw [if_neg h]
    by_contra hn
    have hx := (hd x).resolve_left (Nat.ne_of_gt
      (q7 G u (Or.inl hsrc) (Nat.pos_of_ne_zero hn)))
    exact h ((q18 hk v hP u hu hd i (q74 hk p)).mp hx)

def q47 (j : Fin R) : q4 N R k → Prop
  | .inr (.inl (j',_)) => j'=j
  | _ => False

def q34 (j : Fin R) : q4 N R k → Prop
  | .inr (.inr (j',_)) => j'=j
  | _ => False

instance decidableHold (j : Fin R) (x : q4 N R k) : Decidable (q47 j x) :=
  match x with
  | .inl _ => isFalse id
  | .inr (.inl (a,_)) => inferInstanceAs (Decidable (a=j))
  | .inr (.inr _) => isFalse id

instance decidableRelay (j : Fin R) (x : q4 N R k) : Decidable (q34 j x) :=
  match x with
  | .inl _ => isFalse id
  | .inr (.inl _) => isFalse id
  | .inr (.inr (a,_)) => inferInstanceAs (Decidable (a=j))

noncomputable def q35 (u : q16 N R k → ℕ) (j : Fin R) : ℕ :=
  ∑ a : Fin R × Fin (q5 N k) × Fin 2,
    if a.1=j then u (q14 a.1 a.2.1 a.2.2) else 0

noncomputable def q26 (u : q16 N R k → ℕ) (j : Fin R) : ℕ :=
  ∑ p : Fin N × q32 k, if q81 v hP p.1 p.2=j then u (q25 p.1 p.2) else 0

lemma q104 (u : q16 N R k → ℕ)
    (hd : ∀ x, q12 (q11 (q20 hk v hP) u) x = 0 ∨ q12 (q11 (q20 hk v hP) u) x = 6)
    (j : Fin R) : 6 ∣ q26 v hP u j := by
  classical
  have hh : 6 ∣ ∑ x : q4 N R k,
      if q47 j x then q12 (q11 (q20 hk v hP) u) x else 0 := by
    apply Finset.dvd_sum
    intro x _
    split
    · rcases hd x with h | h <;> rw [h] <;> decide
    · decide
  have hr : 6 ∣ ∑ x : q4 N R k,
      if q34 j x then q12 (q11 (q20 hk v hP) u) x else 0 := by
    apply Finset.dvd_sum
    intro x _
    split
    · rcases hd x with h | h <;> rw [h] <;> decide
    · decide
  have hh_eval : (∑ x : q4 N R k,
      if q47 j x then q12 (q11 (q20 hk v hP) u) x else 0) =
        q35 u j + q26 v hP u j := by
    rw [q39]
    simp [Fintype.sum_sum_type, q20,q40,q41,tv,hv,rv,q47,decidableHold,q35,
      q26,q14,q25] <;> congr 1 <;> apply Finset.sum_congr rfl <;>
      intro x _ <;> split <;> simp_all
  have hr_eval : (∑ x : q4 N R k,
      if q34 j x then q12 (q11 (q20 hk v hP) u) x else 0) = q35 u j := by
    rw [q39]
    simp [Fintype.sum_sum_type, q20,q40,q41,tv,hv,rv,q34,decidableRelay,q35,
      q14,q25] <;> apply Finset.sum_congr rfl <;> intro x _ <;> split <;> simp_all
  rw [hh_eval] at hh
  rw [hr_eval] at hr
  exact (Nat.dvd_add_iff_right hr).mpr hh

lemma q75 (i : Fin N) (j : Fin R) :
    (∑ p : q32 k, if q81 v hP i p=j then (1 : ℕ) else 0) = v i j := by
  classical
  calc
    _ = ∑ b : (Σ j' : Fin R, Fin (v i j')), if b.1=j then (1 : ℕ) else 0 := by
      exact Fintype.sum_equiv (q61 v hP i) _ _ fun p => rfl
    _ = _ := by
      rw [Fintype.sum_sigma]
      have H (j' : Fin R) : (∑ _ : Fin (v i j'), if j'=j then (1 : ℕ) else 0) =
          if j'=j then v i j' else 0 := by
        by_cases h : j'=j <;> simp [h]
      simp_rw [H]
      exact Fintype.sum_ite_eq' j (v i)

lemma q95 (u : q16 N R k → ℕ) (hu : ∀ e, u e ≤ q48 e)
    (hd : ∀ x, q12 (q11 (q20 hk v hP) u) x = 0 ∨ q12 (q11 (q20 hk v hP) u) x = 6)
    (j : Fin R) :
    q26 v hP u j = ∑ i ∈ q28 hk v hP u, v i j := by
  classical
  unfold q26
  have hf : Finset.univ.filter (fun i => i ∈ q28 hk v hP u) = q28 hk v hP u := by
    ext i
    simp
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [← hf, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [q38 hk v hP u hu hd]
  by_cases h : i ∈ q28 hk v hP u
  · simp [h,q75 v hP i j]
  · simp [h]

lemma q33 (u : q16 N R k → ℕ) (hu : ∀ e, u e ≤ q48 e)
    (hd : ∀ x, q12 (q11 (q20 hk v hP) u) x = 0 ∨ q12 (q11 (q20 hk v hP) u) x = 6)
    (h0 : ∀ i p, u (q25 i p) = 0) (j : Fin R) :
    ∀ a b, u (q14 j a b) = 0 := by
  classical
  have H : ∀ t (ht : t < q5 N k) (b : Fin 2), u (q14 j ⟨t,ht⟩ b) = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht b
      let a : Fin (q5 N k) := ⟨t,ht⟩
      have hPrev : (∑ d : Fin (q5 N k),
          if q8 d 1 = a.castSucc then u (q14 j d 1) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro d _
        by_cases hd' : q8 d 1 = a.castSucc
        · rw [if_pos hd']
          have hv' : d.val + 1 = t := congrArg (fun q : Fin (q5 N k+1) => q.val) hd'
          exact ih d.val (by omega) d.isLt 1
        · simp [hd']
      have hNext : (∑ d : Fin (q5 N k),
          if q8 d 0 = a.castSucc then u (q14 j d 0) else 0) = u (q14 j a 0) := by
        rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
        · have ha : q8 a 0 = a.castSucc := Fin.ext (by simp)
          simp [ha]
        · intro d _ hd'
          apply if_neg
          intro he
          apply hd'
          have hv' := congrArg Fin.val he
          exact Fin.ext (by simpa only [q27, Fin.val_zero, Fin.val_castSucc, add_zero] using hv')
      have hh := hd (hv j a.castSucc)
      rw [q46] at hh
      simp only [h0,ite_self,Finset.sum_const_zero,add_zero] at hh
      rw [Finset.sum_comm,Fin.sum_univ_two,hNext,hPrev,add_zero] at hh
      have hle₀ : u (q14 j a 0) ≤ 5 := hu _
      have hEdge₀ : u (q14 j a 0)=0 := by omega
      have hr := hd (rv j a)
      rw [q37,Fin.sum_univ_two,hEdge₀,zero_add] at hr
      have hle₁ : u (q14 j a 1) ≤ 5 := hu _
      have hEdge₁ : u (q14 j a 1)=0 := by omega
      change u (q14 j a b)=0
      fin_cases b <;> assumption
  intro a b
  exact H a.val a.isLt b

lemma q52 (u : q16 N R k → ℕ) (hu : ∀ e, u e ≤ q48 e)
    (hd : ∀ x, q12 (q11 (q20 hk v hP) u) x = 0 ∨ q12 (q11 (q20 hk v hP) u) x = 6)
    (hZ : ∀ s : Finset (Fin N), (∀ j, 6 ∣ ∑ i ∈ s, v i j) → s = ∅) :
    ∀ e, u e = 0 := by
  classical
  have hz : q28 hk v hP u = ∅ := by
    apply hZ
    intro j
    rw [← q95 hk v hP u hu hd j]
    exact q104 hk v hP u hd j
  have h0 : ∀ i p, u (q25 i p) = 0 := by
    intro i p
    rw [q38 hk v hP u hu hd, hz]
    simp
  intro e
  rcases e with ⟨i,a⟩ | (⟨j,a,b⟩ | ⟨i,p⟩)
  · change u (q57 i a)=0
    by_contra hn
    let G := q20 hk v hP
    have hsrc : G.src (q57 i a) = tv i (q19 a) := rfl
    have hpos := q7 G u (Or.inl hsrc) (Nat.pos_of_ne_zero hn)
    have hact := (q18 hk v hP u hu hd i (q19 a)).mp
      ((hd _).resolve_left (Nat.ne_of_gt hpos))
    rw [hz] at hact
    exact Finset.notMem_empty _ hact
  · exact q33 hk v hP u hu hd h0 j a b
  · exact h0 i p

lemma q36
    (hZ : ∀ s : Finset (Fin N), (∀ j, 6 ∣ ∑ i ∈ s, v i j) → s = ∅)
    (m : q4 N R k → q4 N R k → ℕ)
    (hs : ∀ x y, m x y = m y x) (hl : ∀ x y, m x y ≤ q11 (q20 hk v hP) q48 x y)
    (hd : ∀ x, q12 m x=0 ∨ q12 m x=6) : ∀ x y, m x y=0 := by
  obtain ⟨u, hu, rfl⟩ := q63 (q20 hk v hP) q48 m hs hl
  have hz := q52 hk v hP u hu hd hZ
  intro x y
  simp [q11,hz]

end Select

end SixReg


open scoped BigOperators

namespace SixReg

def ExactStatement : Prop :=
  ∀ (n : ℕ) (m : Fin n → Fin n → ℕ),
    (∀ x y, m x y = m y x) →
    (∀ x, m x x = 0) →
    10*n < (∑ x, q12 m x) →
    (∀ x, q12 m x ≤ 11) →
    ∃ m' : Fin n → Fin n → ℕ, (∀ x y, m' x y = m' y x) ∧
      (∀ x y, m' x y ≤ m x y) ∧
      (∃ x y, 0 < m' x y) ∧
      (∀ x, q12 m' x = 0 ∨ q12 m' x = 6)

theorem exists_counterexample (N R k : ℕ) (hk : 0 < k)
    (hDensity : 5*R < N) (v : Fin N → Fin R → ℕ)
    (hPort : ∀ i, ∑ j, v i j = 4*k+2)
    (hZero : ∀ s : Finset (Fin N), (∀ j, 6 ∣ ∑ i ∈ s, v i j) → s = ∅) :
    ¬ ExactStatement := by
  classical
  intro statement
  unfold ExactStatement at statement
  let W := q4 N R k
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let G := q20 hk v hPort
  let A : W → W → ℕ := q11 G q48
  let m : Fin (Fintype.card W) → Fin (Fintype.card W) → ℕ :=
    fun i j => A (e.symm i) (e.symm j)
  have hm (x : W) : q12 m (e x) = q12 A x := by
    unfold q12
    symm
    apply Fintype.sum_equiv e
    intro y
    simp [m]
  have htotal : (∑ i, q12 m i) = ∑ x, q12 A x := by
    symm
    apply Fintype.sum_equiv e
    intro x
    exact (hm x).symm
  have hsym (i j : Fin (Fintype.card W)) : m i j = m j i := q42 G q48 _ _
  have hdiag (i : Fin (Fintype.card W)) : m i i = 0 := q91 G q48 _
  have hsum : 10 * Fintype.card W < ∑ i, q12 m i := by
    rw [htotal]
    exact q64 hk v hPort hDensity
  have hmax (i : Fin (Fintype.card W)) : q12 m i ≤ 11 := by
    have hi := hm (e.symm i)
    rw [e.apply_symm_apply] at hi
    rw [hi]
    exact q72 hk v hPort (e.symm i)
  obtain ⟨u, hus, hul, ⟨i,j,hpos⟩, hud⟩ :=
    statement (Fintype.card W) m hsym hdiag hsum hmax
  let B : W → W → ℕ := fun x y => u (e x) (e y)
  have hbdeg (x : W) : q12 B x = q12 u (e x) := by
    unfold q12
    apply Fintype.sum_equiv e
    intro y
    rfl
  have hs (x y : W) : B x y = B y x := hus _ _
  have hl (x y : W) : B x y ≤ A x y := by
    simpa [B,m] using hul (e x) (e y)
  have hd (x : W) : q12 B x = 0 ∨ q12 B x = 6 := by
    rw [hbdeg]
    exact hud _
  have hz := q36 hk v hPort hZero B hs hl hd (e.symm i) (e.symm j)
  have hz' : u i j = 0 := by simpa [B] using hz
  exact (Nat.ne_of_gt hpos) hz'

end SixReg

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469713.main) := by
  change ¬ SixReg.ExactStatement
  exact SixReg.exists_counterexample 456 91 6 (by decide) (by decide)
    C6Seed469713.finalEntry C6Seed469713.final_mass C6Seed469713.final_zero
