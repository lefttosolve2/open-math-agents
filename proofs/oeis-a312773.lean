import OMAStatements.S_oeis_a312773

namespace OMA.S_oeis_a312773






abbrev V := ℤ × ℤ × Fin 8

def tgetN (T B k : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul B k)) (Nat.pow 2 B)

def tget (T B off k : ℕ) : ℤ := Int.subNatNat (tgetN T B k) off

def CcT (s : ℕ) : ℕ :=
  match s with
  | 0 => 654838303146
  | 1 => 659419531417
  | 2 => 586422978712
  | 3 => 664573273446
  | 4 => 737586599287
  | 5 => 659705788296
  | 6 => 664287012471
  | 7 => 733005375112
  | _ => 0

def Ac (i : Fin 10) : ℤ := tget 444691290230 4 8 i.val

def Bc (i : Fin 10) : ℤ := tget 742437307205 4 8 i.val

def Cc (s : Fin 8) (i : Fin 10) : ℤ := tget (CcT s.val) 4 8 i.val

def pot (v : V) (i : Fin 10) : ℤ := Ac i * v.1 + Bc i * v.2.1 + Cc v.2.2 i

def F (v : V) : ℤ := max (max (max (max (max (max (max (max (max (pot v 0) (pot v 1)) (pot v 2)) (pot v 3)) (pot v 4)) (pot v 5)) (pot v 6)) (pot v 7)) (pot v 8)) (pot v 9)

theorem le_F0 (v : V) : pot v 0 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_refl _)))))))))
theorem le_F1 (v : V) : pot v 1 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))))
theorem le_F2 (v : V) : pot v 2 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))))
theorem le_F3 (v : V) : pot v 3 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))
theorem le_F4 (v : V) : pot v 4 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))
theorem le_F5 (v : V) : pot v 5 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))
theorem le_F6 (v : V) : pot v 6 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
theorem le_F7 (v : V) : pot v 7 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
theorem le_F8 (v : V) : pot v 8 ≤ F v := le_max_of_le_left (le_max_right _ _)
theorem le_F9 (v : V) : pot v 9 ≤ F v := le_max_right _ _

theorem le_F (v : V) (i : Fin 10) : pot v i ≤ F v := by
  fin_cases i
  exacts [le_F0 v, le_F1 v, le_F2 v, le_F3 v, le_F4 v, le_F5 v, le_F6 v, le_F7 v, le_F8 v, le_F9 v]

theorem F_le (v : V) (t : ℤ) (h0 : pot v 0 ≤ t) (h1 : pot v 1 ≤ t) (h2 : pot v 2 ≤ t) (h3 : pot v 3 ≤ t) (h4 : pot v 4 ≤ t) (h5 : pot v 5 ≤ t) (h6 : pot v 6 ≤ t) (h7 : pot v 7 ≤ t) (h8 : pot v 8 ≤ t) (h9 : pot v 9 ≤ t) : F v ≤ t :=
  max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (h0) h1) h2) h3) h4) h5) h6) h7) h8) h9

theorem F_le_all (v : V) (t : ℤ) (h : ∀ i, pot v i ≤ t) : F v ≤ t :=
  F_le v t (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9)

theorem max_ex {v : V} {a b : ℤ} (ha : ∃ i, a = pot v i) (hb : ∃ i, b = pot v i) :
    ∃ i, max a b = pot v i := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem exists_F (v : V) : ∃ i, F v = pot v i :=
  max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (⟨0, rfl⟩) ⟨1, rfl⟩) ⟨2, rfl⟩) ⟨3, rfl⟩) ⟨4, rfl⟩) ⟨5, rfl⟩) ⟨6, rfl⟩) ⟨7, rfl⟩) ⟨8, rfl⟩) ⟨9, rfl⟩

def R0N (s : Fin 8) : ℕ := tgetN 2879043705 4 s.val

def R0c (s : Fin 8) : ℤ := (R0N s : ℤ)

def repB (s : Fin 8) (t : Fin 10) : Bool := decide (tgetN 1125898865639423 1 (s.val * 10 + t.val) = 1)

def repC (s : Fin 8) : Bool := decide (tgetN 31 1 s.val = 1)

def piS (s : Fin 8) : Fin 8 := ⟨tgetN 9206925 3 s.val % 8, Nat.mod_lt _ (by norm_num)⟩

def tauX (s : Fin 8) : ℤ := tget 2560198809 4 8 s.val

def tauY (s : Fin 8) : ℤ := tget 2005366920 4 8 s.val

def rhoP (t : Fin 10) : Fin 10 := ⟨tgetN 288317081445 4 t.val % 10, Nat.mod_lt _ (by norm_num)⟩

def sig (v : V) : V :=
  ((-1) * v.1 + 0 * v.2.1 + tauX v.2.2, 0 * v.1 + (-1) * v.2.1 + tauY v.2.2, piS v.2.2)

def dl (e : Fin 8 × Fin 8 × ℤ × ℤ) (j : Fin 10) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

theorem shift (x y : ℤ) (e : Fin 8 × Fin 8 × ℤ × ℤ) (j : Fin 10) :
    pot (x + e.2.2.1, y + e.2.2.2, e.2.1) j = pot (x, y, e.1) j + dl e j := by
  simp only [pot, dl]
  ring

theorem pair_of {a f b : ℤ} (hl : a ≤ f) (hf : f = b) : a ≤ b + 0 := by omega

theorem bound_of {r f b : ℤ} (hr : r < f) (hf : f = b) : r + 1 ≤ b := by omega

theorem not_pair2 {a b : ℤ} (h : ¬ a ≤ b + (-2)) : b ≤ a + 1 := by omega

theorem farkas (x y : ℤ) (s : Fin 8) (a1 b1 a2 b2 a3 b3 i0 : Fin 10) (t1 t2 t3 r l1 l2 l3 l0 : ℤ)
    (hc : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ l0 ∧
      l1 * (Ac a1 - Ac b1) + l2 * (Ac a2 - Ac b2) + l3 * (Ac a3 - Ac b3) - l0 * Ac i0 = 0 ∧
      l1 * (Bc a1 - Bc b1) + l2 * (Bc a2 - Bc b2) + l3 * (Bc a3 - Bc b3) - l0 * Bc i0 = 0 ∧
      0 < l1 * (Cc s a1 - Cc s b1 - t1) + l2 * (Cc s a2 - Cc s b2 - t2) +
        l3 * (Cc s a3 - Cc s b3 - t3) + l0 * (r - Cc s i0))
    (h1 : pot (x, y, s) a1 ≤ pot (x, y, s) b1 + t1) (h2 : pot (x, y, s) a2 ≤ pot (x, y, s) b2 + t2)
    (h3 : pot (x, y, s) a3 ≤ pot (x, y, s) b3 + t3) (h0 : r ≤ pot (x, y, s) i0) : False := by
  obtain ⟨hl1, hl2, hl3, hl0, hx, hy, hk⟩ := hc
  have e1 := mul_le_mul_of_nonneg_left h1 hl1
  have e2 := mul_le_mul_of_nonneg_left h2 hl2
  have e3 := mul_le_mul_of_nonneg_left h3 hl3
  have e0 := mul_le_mul_of_nonneg_left h0 hl0
  have hx' : (l1 * (Ac a1 - Ac b1) + l2 * (Ac a2 - Ac b2) + l3 * (Ac a3 - Ac b3) - l0 * Ac i0) * x = 0 := by
    rw [hx, zero_mul]
  have hy' : (l1 * (Bc a1 - Bc b1) + l2 * (Bc a2 - Bc b2) + l3 * (Bc a3 - Bc b3) - l0 * Bc i0) * y = 0 := by
    rw [hy, zero_mul]
  simp only [pot] at e1 e2 e3 e0
  nlinarith [e1, e2, e3, e0, hx', hy', hk]

def nb (t : Fin 10) (k : Fin 4) : Fin 10 :=
  ⟨(tget 825496364750057725838447900608164458232139489545 4 0 (t.val * 4 + k.val)).toNat % 10, Nat.mod_lt _ (by norm_num)⟩

def real (t : Fin 10) (k : Fin 4) : Bool := decide (nb t k ≠ t)

def facetB (t : Fin 10) : Bool := decide (tget 693 1 0 t.val = 1)

def nonadj (t j : Fin 10) : Bool :=
  decide (j ≠ t) && decide (j ≠ nb t 0) && decide (j ≠ nb t 1) && decide (j ≠ nb t 2) && decide (j ≠ nb t 3)

def fd (t j : Fin 10) (f : ℕ) : ℤ := tget 634958411437995962488381697649386537574747867130716987977627965777914357286956131856115026862894636860068986012263975761045972090813500973868501442440155656683979695945982225599808862389269428274210567900014600985104445827465243208782437037161368700414604603084787554097066291127354710667846242141881341862907587812455025017486529925474787558390196489317996476007295190806285220322122138124017955131527514597861066046677095528687852470229961246765482420994348335068514108337297519630902849248789931521206139694468086974165550922761557508622888300612492991901088843156102231174321514502666028344916501841150800103086131338687464750551584334634514532283596865023256302537741368362120746467670365441803474546165472736915759185152572504371759225888506725444707594684435750692274996377541052045991875839866638291222401957903433162542423086955939846053037274623690986773097981394484334114602804830795643503120 5 16 ((t.val * 10 + j.val) * 6 + f)

def fk1 (t j : Fin 10) : Fin 10 := ⟨(fd t j 0).toNat % 10, Nat.mod_lt _ (by norm_num)⟩

def fk2 (t j : Fin 10) : Fin 10 := ⟨(fd t j 1).toNat % 10, Nat.mod_lt _ (by norm_num)⟩

def farXY (t j : Fin 10) : Bool :=
  decide (0 ≤ fd t j 2 ∧ 0 ≤ fd t j 3 ∧ 0 ≤ fd t j 5 ∧ 0 ≤ fd t j 4 ∧
    fd t j 2 * (Ac (fk1 t j) - Ac t) + fd t j 3 * (Ac (fk2 t j) - Ac t) + fd t j 5 * (Ac t - Ac j) -
      fd t j 4 * Ac t = 0 ∧
    fd t j 2 * (Bc (fk1 t j) - Bc t) + fd t j 3 * (Bc (fk2 t j) - Bc t) + fd t j 5 * (Bc t - Bc j) -
      fd t j 4 * Bc t = 0)

def farC (s : Fin 8) (t j : Fin 10) : Bool :=
  decide (0 < fd t j 2 * (Cc s (fk1 t j) - Cc s t - 0) + fd t j 3 * (Cc s (fk2 t j) - Cc s t - 0) +
    fd t j 5 * (Cc s t - Cc s j - 1) + fd t j 4 * (R0c s + 1 - Cc s t))

def farsOK (t : Fin 10) : Bool :=
  (List.finRange 10).all fun j => !nonadj t j || (farXY t j && (List.finRange 8).all fun s => !repB s t || farC s t j)

theorem far (s : Fin 8) (t j : Fin 10) (hxy : farXY t j = true) (hc0 : farC s t j = true) (x y : ℤ)
    (h : F (x, y, s) = pot (x, y, s) t) (hF : R0c s < F (x, y, s)) :
    pot (x, y, s) j ≤ pot (x, y, s) t + (-2) := by
  by_contra hc
  have q := of_decide_eq_true hxy
  exact farkas x y s (fk1 t j) t (fk2 t j) t t j t 0 0 1 (R0c s + 1) (fd t j 2) (fd t j 3) (fd t j 5) (fd t j 4)
    ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, of_decide_eq_true hc0⟩
    (pair_of (le_F _ _) h) (pair_of (le_F _ _) h) (not_pair2 hc) (bound_of hF h)

def sd (t : Fin 10) (i f : ℕ) : ℤ := tget 5530367004832347462959659221498770665243014498761998169545195019360585296363374837454588695043707213964188575327944713899075373070369660191651064830490193044742672997938972855841672406221704081719740467728268870835472847214234234647529599825221962004375112896307497875742546018462734902607043001931280 5 16 ((t.val * 4 + i) * 5 + f)

def sk (t : Fin 10) (i : ℕ) : Fin 10 := ⟨(sd t i 0).toNat % 10, Nat.mod_lt _ (by norm_num)⟩

def sideXY (t : Fin 10) (kl kr : Fin 4) (i : ℕ) : Bool :=
  decide (0 ≤ sd t i 1 ∧ 0 ≤ sd t i 2 ∧ 0 ≤ sd t i 3 ∧ 0 ≤ sd t i 4 ∧
    sd t i 1 * (Ac (sk t i) - Ac t) + sd t i 2 * (Ac t - Ac (nb t kl)) + sd t i 3 * (Ac t - Ac (nb t kr)) -
      sd t i 4 * Ac t = 0 ∧
    sd t i 1 * (Bc (sk t i) - Bc t) + sd t i 2 * (Bc t - Bc (nb t kl)) + sd t i 3 * (Bc t - Bc (nb t kr)) -
      sd t i 4 * Bc t = 0)

def sideC (s : Fin 8) (t : Fin 10) (kl kr : Fin 4) (i : ℕ) : Bool :=
  decide (0 < sd t i 1 * (Cc s (sk t i) - Cc s t - 0) + sd t i 2 * (Cc s t - Cc s (nb t kl) - 1) +
    sd t i 3 * (Cc s t - Cc s (nb t kr) - 1) + sd t i 4 * (R0c s + 1 - Cc s t))

def sideOK (t : Fin 10) (kl kr : Fin 4) (i : ℕ) : Bool :=
  !(real t kl && real t kr) || (sideXY t kl kr i && (List.finRange 8).all fun s => !repB s t || sideC s t kl kr i)

def sidesOK : Bool :=
  (List.finRange 10).all fun t =>
    !facetB t || (sideOK t 0 2 0 && sideOK t 0 3 1 && sideOK t 1 2 2 && sideOK t 1 3 3)

theorem side (s : Fin 8) (t : Fin 10) (kl kr : Fin 4) (i : ℕ) (hxy : sideXY t kl kr i = true)
    (hc0 : sideC s t kl kr i = true) (x y : ℤ) (hL : pot (x, y, s) t ≤ pot (x, y, s) (nb t kl) + 1)
    (hR : pot (x, y, s) t ≤ pot (x, y, s) (nb t kr) + 1) (h : F (x, y, s) = pot (x, y, s) t)
    (hF : R0c s < F (x, y, s)) : False := by
  have q := of_decide_eq_true hxy
  exact farkas x y s (sk t i) t t (nb t kl) t (nb t kr) t 0 1 1 (R0c s + 1) (sd t i 1) (sd t i 2) (sd t i 3)
    (sd t i 4) ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, of_decide_eq_true hc0⟩
    (pair_of (le_F _ _) h) hL hR (bound_of hF h)

def srcv (p : ℕ) : ℕ := tgetN 324517138826623937186867467030528 3 p

def tgtv (p : ℕ) : ℕ := tgetN 277338135724956964130247571736785 3 p

def tgtF (p : ℕ) : Fin 8 := ⟨tgtv p % 8, Nat.mod_lt _ (by norm_num)⟩

def dxv (p : ℕ) : ℤ := tget 11806598548197968655096295108072066153744248 4 8 p

def dyv (p : ℕ) : ℤ := tget 11893730772549665675486011560265780466055048 4 8 p

def dlvN (p : ℕ) (j : Fin 10) : ℕ := tgetN 14323920189609543538205504263618343325110195966243111519083287913046050548402960893723778962749045721313768150648596460042410518250575431075681711805360571827373830439457036341504780329458700555303874389049858972556251327001606476350061266391375271765911338015611260718551507114768011880222204939949232316591117881822612729861029969154137876815432177741193401313667915835344317093266387414406218361461999797754646763073745970123016055 4 (p * 10 + j.val)

def dlv (p : ℕ) (j : Fin 10) : ℤ := (dlvN p j : ℤ) - 8

def dlOKl : List (Fin 8 × Fin 8 × ℤ × ℤ) → ℕ → Bool
  | [], _ => true
  | e :: l, p => decide (srcv p = e.1.val ∧ tgtv p = e.2.1.val ∧ dxv p = e.2.2.1 ∧ dyv p = e.2.2.2 ∧
        (e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1)) &&
      ((List.finRange 10).all fun j => decide (dlv p j = dl e j ∧ dl e j ≤ 1 ∧ -dl e j ≤ 1)) && dlOKl l (p + 1)

def dlOK : Bool := dlOKl E 0

def scl (d : ℤ) : Fin 3 := if 2 ≤ d then 2 else if d = 1 then 1 else 0

theorem scl_le (d : ℤ) (hd : 0 ≤ d) : ((scl d).val : ℤ) ≤ d := by
  have e2 : ((2 : Fin 3).val : ℤ) = 2 := rfl
  have e1 : ((1 : Fin 3).val : ℤ) = 1 := rfl
  have e0 : ((0 : Fin 3).val : ℤ) = 0 := rfl
  unfold scl
  split_ifs <;> omega

theorem scl_eq (d : ℤ) (hd : 0 ≤ d) (h1 : (scl d).val ≤ 1) : d = (scl d).val := by
  have e2 : (2 : Fin 3).val = 2 := rfl
  have e1 : (1 : Fin 3).val = 1 := rfl
  have e0 : (0 : Fin 3).val = 0 := rfl
  unfold scl at *
  split_ifs at * <;> omega

def padOK (t : Fin 10) (c0 c1 c2 c3 : ℕ) : Bool :=
  (real t 0 || decide (c0 = 0)) && (real t 1 || decide (c1 = 0)) && (real t 2 || decide (c2 = 0)) &&
    (real t 3 || decide (c3 = 0))

def closeL (t : Fin 10) (c0 c1 : ℕ) : Bool := (real t 0 && decide (c0 ≤ 1)) || (real t 1 && decide (c1 ≤ 1))

def closeR (t : Fin 10) (c2 c3 : ℕ) : Bool := (real t 2 && decide (c2 ≤ 1)) || (real t 3 && decide (c3 ≤ 1))

def adm (t : Fin 10) (c0 c1 c2 c3 : ℕ) : Bool :=
  padOK t c0 c1 c2 c3 && (!facetB t || !closeL t c0 c1 || !closeR t c2 c3)

def cv (c0 c1 c2 c3 : ℕ) (k : Fin 4) : ℕ :=
  if k.val = 0 then c0 else if k.val = 1 then c1 else if k.val = 2 then c2 else c3

def dA (t : Fin 10) (k : Fin 4) : ℤ := Ac t - Ac (nb t k)
def dB (t : Fin 10) (k : Fin 4) : ℤ := Bc t - Bc (nb t k)
def dC (s : Fin 8) (t : Fin 10) (k : Fin 4) : ℤ := Cc s t - Cc s (nb t k)

def tri (a b c : ℤ × ℤ × ℤ) (sg : ℤ) : Bool :=
  let m1 := sg * (b.1 * c.2.1 - b.2.1 * c.1)
  let m2 := sg * (c.1 * a.2.1 - c.2.1 * a.1)
  let m3 := sg * (a.1 * b.2.1 - a.2.1 * b.1)
  decide (0 ≤ m1 ∧ 0 ≤ m2 ∧ 0 ≤ m3 ∧ 0 < m1 * a.2.2 + m2 * b.2.2 + m3 * c.2.2)

theorem tri_contra (x y : ℤ) (a b c : ℤ × ℤ × ℤ) (sg : ℤ) (ht : tri a b c sg = true)
    (ha : a.1 * x + a.2.1 * y + a.2.2 ≤ 0) (hb : b.1 * x + b.2.1 * y + b.2.2 ≤ 0)
    (hc : c.1 * x + c.2.1 * y + c.2.2 ≤ 0) : False := by
  unfold tri at ht; simp only [decide_eq_true_eq] at ht
  obtain ⟨m1, m2, m3, hp⟩ := ht
  have e1 := mul_nonpos_of_nonneg_of_nonpos m1 ha
  have e2 := mul_nonpos_of_nonneg_of_nonpos m2 hb
  have e3 := mul_nonpos_of_nonneg_of_nonpos m3 hc
  have hid : sg * (b.1 * c.2.1 - b.2.1 * c.1) * (a.1 * x + a.2.1 * y + a.2.2) +
      sg * (c.1 * a.2.1 - c.2.1 * a.1) * (b.1 * x + b.2.1 * y + b.2.2) +
      sg * (a.1 * b.2.1 - a.2.1 * b.1) * (c.1 * x + c.2.1 * y + c.2.2) =
      sg * (b.1 * c.2.1 - b.2.1 * c.1) * a.2.2 + sg * (c.1 * a.2.1 - c.2.1 * a.1) * b.2.2 +
        sg * (a.1 * b.2.1 - a.2.1 * b.1) * c.2.2 := by ring
  linarith

def tri2 (a b c : ℤ × ℤ × ℤ) : Bool := tri a b c 1 || tri a b c (-1)

theorem tri2_contra (x y : ℤ) (a b c : ℤ × ℤ × ℤ) (ht : tri2 a b c = true)
    (ha : a.1 * x + a.2.1 * y + a.2.2 ≤ 0) (hb : b.1 * x + b.2.1 * y + b.2.2 ≤ 0)
    (hc : c.1 * x + c.2.1 * y + c.2.2 ≤ 0) : False := by
  unfold tri2 at ht; simp only [Bool.or_eq_true] at ht
  rcases ht with h | h
  · exact tri_contra x y a b c 1 h ha hb hc
  · exact tri_contra x y a b c (-1) h ha hb hc

def slotV (s : Fin 8) (t : Fin 10) (c : ℕ) (k : Fin 4) (sg : ℤ) : ℤ × ℤ × ℤ :=
  (-sg * dA t k, -sg * dB t k, sg * ((c : ℤ) - dC s t k))

theorem slotV_le (x y : ℤ) (s : Fin 8) (t : Fin 10) (c : ℕ) (k : Fin 4) (sg : ℤ)
    (hq : sg * (c : ℤ) ≤ sg * (pot (x, y, s) t - pot (x, y, s) (nb t k))) :
    (slotV s t c k sg).1 * x + (slotV s t c k sg).2.1 * y + (slotV s t c k sg).2.2 ≤ 0 := by
  have hid : (slotV s t c k sg).1 * x + (slotV s t c k sg).2.1 * y + (slotV s t c k sg).2.2 =
      sg * (c : ℤ) - sg * (pot (x, y, s) t - pot (x, y, s) (nb t k)) := by
    simp only [slotV, pot, dA, dB, dC]; ring
  linarith

def ok0 (s : Fin 8) (t : Fin 10) (c0 c1 c2 c3 : ℕ) : Bool :=
  (List.range 36).any fun p =>
    Nat.beq (srcv p) s.val && Nat.ble (Nat.add (dlvN p t) 1) 8 &&
      Nat.ble (Nat.add (dlvN p (nb t 0)) 1) (Nat.add c0 8) &&
      Nat.ble (Nat.add (dlvN p (nb t 1)) 1) (Nat.add c1 8) &&
      Nat.ble (Nat.add (dlvN p (nb t 2)) 1) (Nat.add c2 8) &&
      Nat.ble (Nat.add (dlvN p (nb t 3)) 1) (Nat.add c3 8)

def ok2 (s : Fin 8) (t : Fin 10) (c0 c1 c2 c3 : ℕ) : Bool :=
  (List.finRange 4).any fun k =>
    decide (cv c0 c1 c2 c3 k ≤ 1 ∧
      ¬ (Int.gcd (dA t k) (dB t k) : ℤ) ∣ (cv c0 c1 c2 c3 k : ℤ) - dC s t k)

def ok1 (s : Fin 8) (t : Fin 10) (c0 c1 c2 c3 : ℕ) : Bool :=
  (List.finRange 4).any fun k1 => (List.finRange 4).any fun k2 =>
    ([1, -1] : List ℤ).any fun s1 => ([1, -1] : List ℤ).any fun s2 =>
      decide ((s1 < 0 → cv c0 c1 c2 c3 k1 ≤ 1) ∧ (s2 < 0 → cv c0 c1 c2 c3 k2 ≤ 1)) &&
        tri2 (slotV s t (cv c0 c1 c2 c3 k1) k1 s1) (slotV s t (cv c0 c1 c2 c3 k2) k2 s2)
          (-Ac t, -Bc t, R0c s + 1 - Cc s t)

def ruleOK (s : Fin 8) (t : Fin 10) (c0 c1 c2 c3 : ℕ) : Bool :=
  ok0 s t c0 c1 c2 c3 || ok2 s t c0 c1 c2 c3 || ok1 s t c0 c1 c2 c3

def rulesOK (t : Fin 10) : Bool :=
  (List.range 3).all fun c0 => (List.range 3).all fun c1 => (List.range 3).all fun c2 => (List.range 3).all fun c3 =>
    !adm t c0 c1 c2 c3 || (List.finRange 8).all fun s => !repB s t || ruleOK s t c0 c1 c2 c3

def tables_ok_dec : PLift (sidesOK = true ∧ dlOK = true) := ⟨by
  decide +kernel⟩

theorem tables_ok : sidesOK = true ∧ dlOK = true := tables_ok_dec.down

def farsOK0_dec : PLift (farsOK 0 = true) := ⟨by
  decide +kernel⟩

def farsOK1_dec : PLift (farsOK 1 = true) := ⟨by
  decide +kernel⟩

def farsOK2_dec : PLift (farsOK 2 = true) := ⟨by
  decide +kernel⟩

def farsOK3_dec : PLift (farsOK 3 = true) := ⟨by
  decide +kernel⟩

def farsOK4_dec : PLift (farsOK 4 = true) := ⟨by
  decide +kernel⟩

def farsOK5_dec : PLift (farsOK 5 = true) := ⟨by
  decide +kernel⟩

def farsOK6_dec : PLift (farsOK 6 = true) := ⟨by
  decide +kernel⟩

def farsOK7_dec : PLift (farsOK 7 = true) := ⟨by
  decide +kernel⟩

def farsOK8_dec : PLift (farsOK 8 = true) := ⟨by
  decide +kernel⟩

def farsOK9_dec : PLift (farsOK 9 = true) := ⟨by
  decide +kernel⟩

theorem farsOK_all (k : Fin 10) : farsOK k = true := by
  fin_cases k
  exacts [farsOK0_dec.down, farsOK1_dec.down, farsOK2_dec.down, farsOK3_dec.down, farsOK4_dec.down, farsOK5_dec.down, farsOK6_dec.down, farsOK7_dec.down, farsOK8_dec.down, farsOK9_dec.down]

def rulesOK0_dec : PLift (rulesOK 0 = true) := ⟨by
  decide +kernel⟩

def rulesOK1_dec : PLift (rulesOK 1 = true) := ⟨by
  decide +kernel⟩

def rulesOK2_dec : PLift (rulesOK 2 = true) := ⟨by
  decide +kernel⟩

def rulesOK3_dec : PLift (rulesOK 3 = true) := ⟨by
  decide +kernel⟩

def rulesOK4_dec : PLift (rulesOK 4 = true) := ⟨by
  decide +kernel⟩

def rulesOK5_dec : PLift (rulesOK 5 = true) := ⟨by
  decide +kernel⟩

def rulesOK6_dec : PLift (rulesOK 6 = true) := ⟨by
  decide +kernel⟩

def rulesOK7_dec : PLift (rulesOK 7 = true) := ⟨by
  decide +kernel⟩

def rulesOK8_dec : PLift (rulesOK 8 = true) := ⟨by
  decide +kernel⟩

def rulesOK9_dec : PLift (rulesOK 9 = true) := ⟨by
  decide +kernel⟩

theorem rulesOK_all (k : Fin 10) : rulesOK k = true := by
  fin_cases k
  exacts [rulesOK0_dec.down, rulesOK1_dec.down, rulesOK2_dec.down, rulesOK3_dec.down, rulesOK4_dec.down, rulesOK5_dec.down, rulesOK6_dec.down, rulesOK7_dec.down, rulesOK8_dec.down, rulesOK9_dec.down]

theorem far_ok (s : Fin 8) (t j : Fin 10) (hrep : repB s t = true) (hjt : j ≠ t) (hjn : ∀ k, j ≠ nb t k) :
    farXY t j = true ∧ farC s t j = true := by
  have h := farsOK_all t
  unfold farsOK at h
  simp only [List.all_eq_true, List.mem_finRange, forall_const] at h
  have hn : nonadj t j = true := by simp [nonadj, hjt, hjn]
  have h' := h j
  rw [hn] at h'
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const] at h'
  have h2 := h'.2 s
  rw [hrep] at h2
  exact ⟨h'.1, by simpa using h2⟩

theorem side_ok (s : Fin 8) (t : Fin 10) (kl kr : Fin 4) (i : ℕ) (hrep : repB s t = true) (hsp : facetB t = true)
    (hi : (kl = 0 ∧ kr = 2 ∧ i = 0) ∨ (kl = 0 ∧ kr = 3 ∧ i = 1) ∨ (kl = 1 ∧ kr = 2 ∧ i = 2) ∨
      (kl = 1 ∧ kr = 3 ∧ i = 3))
    (hl : real t kl = true) (hr : real t kr = true) : sideXY t kl kr i = true ∧ sideC s t kl kr i = true := by
  have h := tables_ok.1
  unfold sidesOK at h
  simp only [List.all_eq_true, List.mem_finRange, forall_const] at h
  have h' := h t
  rw [hsp] at h'
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h'
  have key : sideOK t kl kr i = true := by
    rcases hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact h'.1.1.1
    · exact h'.1.1.2
    · exact h'.1.2
    · exact h'.2
  unfold sideOK at key
  rw [hl, hr] at key
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const] at key
  have h2 := key.2 s
  rw [hrep] at h2
  exact ⟨key.1, by simpa using h2⟩

theorem rule_ok (s : Fin 8) (t : Fin 10) (c0 c1 c2 c3 : ℕ) (hrep : repB s t = true) (h0 : c0 < 3) (h1 : c1 < 3) (h2 : c2 < 3) (h3 : c3 < 3)
    (ha : adm t c0 c1 c2 c3 = true) : ruleOK s t c0 c1 c2 c3 = true := by
  have h := rulesOK_all t
  unfold rulesOK at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h' := h c0 h0 c1 h1 c2 h2 c3 h3
  rw [ha] at h'
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_finRange, forall_const] at h'
  have h4 := h' s
  rw [hrep] at h4
  simpa using h4

theorem dlOKl_spec : ∀ (l : List (Fin 8 × Fin 8 × ℤ × ℤ)) (p : ℕ), dlOKl l p = true →
    ∀ i (hi : i < l.length), (srcv (p + i) = l[i].1.val ∧ tgtv (p + i) = l[i].2.1.val ∧ dxv (p + i) = l[i].2.2.1 ∧
      dyv (p + i) = l[i].2.2.2 ∧ (l[i].2.2.1 ≠ 0 ∨ l[i].2.2.2 ≠ 0 ∨ l[i].1 ≠ l[i].2.1)) ∧
      ∀ j, dlv (p + i) j = dl l[i] j ∧ dl l[i] j ≤ 1 ∧ -dl l[i] j ≤ 1
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | e :: l, p, h, i, hi => by
    simp only [dlOKl, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, forall_const] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    cases i with
    | zero => exact ⟨h1, h2⟩
    | succ i =>
      have h4 := dlOKl_spec l (p + 1) h3 i (by simpa using hi)
      rw [show p + (i + 1) = p + 1 + i by omega]
      exact h4

theorem E_len : E.length = 36 := by
  decide +kernel

theorem edge_of (p : ℕ) (hp : p < 36) : ∃ e ∈ E, e.1.val = srcv p ∧ e.2.1.val = tgtv p ∧
    e.2.2.1 = dxv p ∧ e.2.2.2 = dyv p ∧ ∀ j, dlv p j = dl e j := by
  have hp' : p < E.length := E_len ▸ hp
  obtain ⟨⟨h1, h2, h3, h4, -⟩, h5⟩ := dlOKl_spec E 0 tables_ok.2 p hp'
  simp only [Nat.zero_add] at h1 h2 h3 h4 h5
  exact ⟨E[p], List.getElem_mem hp', h1.symm, h2.symm, h3.symm, h4.symm, fun j => (h5 j).1⟩

theorem E_step : ∀ e ∈ E, ∀ j : Fin 10, dl e j ≤ 1 ∧ -dl e j ≤ 1 := by
  intro e he j
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact ((dlOKl_spec E 0 tables_ok.2 i hi).2 j).2

theorem E_move : ∀ e ∈ E, e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1 := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact (dlOKl_spec E 0 tables_ok.2 i hi).1.2.2.2.2

theorem adj_of_mem (e : Fin 8 × Fin 8 × ℤ × ℤ) (he : e ∈ E) (x y : ℤ) :
    G.Adj (x, y, e.1) (x + e.2.2.1, y + e.2.2.2, e.2.1) := by
  rw [G, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨e, he, rfl, rfl, rfl, rfl⟩⟩
  intro h
  simp only [Prod.mk.injEq] at h
  rcases E_move e he with h' | h' | h' <;> omega

theorem lip (u w : V) (h : G.Adj u w) : F w ≤ F u + 1 := by
  rw [G, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h | h⟩ := h
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := u
    obtain ⟨x', y', s'⟩ := w
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    apply F_le_all
    intro j
    have hs := (E_step e he j).1
    have hu := le_F (x, y, e.1) j
    rw [shift x y e j]
    omega
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := w
    obtain ⟨x', y', s'⟩ := u
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    apply F_le_all
    intro j
    have hs := (E_step e he j).2
    have hu := le_F (x + e.2.2.1, y + e.2.2.2, e.2.1) j
    rw [shift x y e j] at hu
    omega

theorem step_down (v w : V) (hadj : G.Adj v w) (h : ∀ j, pot w j ≤ F v - 1) : F w + 1 = F v := by
  have hw := F_le_all w (F v - 1) h
  have hl := lip w v hadj.symm
  omega

theorem farkas_slot (x y : ℤ) (s : Fin 8) (t : Fin 10) (k1 k2 k3 : Fin 4) (c1 c2 c3 m1 m2 m3 l0 : ℤ)
    (hl0 : 0 ≤ l0)
    (ha : m1 * dA t k1 + m2 * dA t k2 + m3 * dA t k3 + l0 * Ac t = 0)
    (hb : m1 * dB t k1 + m2 * dB t k2 + m3 * dB t k3 + l0 * Bc t = 0)
    (hc : 0 < m1 * (c1 - dC s t k1) + m2 * (c2 - dC s t k2) + m3 * (c3 - dC s t k3) + l0 * (R0c s + 1 - Cc s t))
    (h1 : m1 * c1 ≤ m1 * (pot (x, y, s) t - pot (x, y, s) (nb t k1)))
    (h2 : m2 * c2 ≤ m2 * (pot (x, y, s) t - pot (x, y, s) (nb t k2)))
    (h3 : m3 * c3 ≤ m3 * (pot (x, y, s) t - pot (x, y, s) (nb t k3)))
    (hF : R0c s < pot (x, y, s) t) : False := by
  have e0 := mul_le_mul_of_nonneg_left (show R0c s + 1 ≤ pot (x, y, s) t by omega) hl0
  have ha' : (m1 * dA t k1 + m2 * dA t k2 + m3 * dA t k3 + l0 * Ac t) * x = 0 := by rw [ha, zero_mul]
  have hb' : (m1 * dB t k1 + m2 * dB t k2 + m3 * dB t k3 + l0 * Bc t) * y = 0 := by rw [hb, zero_mul]
  simp only [pot, dA, dB, dC] at h1 h2 h3 e0 ha' hb' hc
  linarith

theorem dvd_contra (x y : ℤ) (a b c g : ℤ) (ha : g ∣ a) (hb : g ∣ b) (hc : ¬ g ∣ c) (e : a * x + b * y = c) :
    False :=
  hc (e ▸ dvd_add (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y))

theorem far_step (s : Fin 8) (t : Fin 10) (x y : ℤ) (h : F (x, y, s) = pot (x, y, s) t)
    (hF : R0c s < F (x, y, s)) (hrep : repB s t = true) : ∃ w, G.Adj (x, y, s) w ∧ F w + 1 = F (x, y, s) := by
  have p : ∀ k, 0 ≤ pot (x, y, s) t - pot (x, y, s) (nb t k) := fun k => by
    have := le_F (x, y, s) (nb t k)
    omega
  obtain ⟨c, hc⟩ : ∃ c : Fin 4 → ℕ, ∀ k, c k = (scl (pot (x, y, s) t - pot (x, y, s) (nb t k))).val :=
    ⟨_, fun _ => rfl⟩
  have c3 : ∀ k, c k < 3 := fun k => by
    rw [hc k]
    exact (scl _).isLt
  have q : ∀ k, (c k : ℤ) ≤ pot (x, y, s) t - pot (x, y, s) (nb t k) := fun k => by
    rw [hc k]
    exact scl_le _ (p k)
  have e : ∀ k, c k ≤ 1 → pot (x, y, s) t - pot (x, y, s) (nb t k) = c k := fun k hk => by
    rw [hc k] at hk ⊢
    exact scl_eq _ (p k) hk
  have hs : ∀ (m : ℤ) k, (m < 0 → c k ≤ 1) →
      m * (c k : ℤ) ≤ m * (pot (x, y, s) t - pot (x, y, s) (nb t k)) := fun m k hk => by
    by_cases hm : m < 0
    · exact le_of_eq (by rw [e k (hk hm)])
    · exact mul_le_mul_of_nonneg_left (q k) (by omega)
  have hcv : ∀ k, cv (c 0) (c 1) (c 2) (c 3) k = c k := by
    intro k
    fin_cases k <;> rfl
  have hpad : padOK t (c 0) (c 1) (c 2) (c 3) = true := by
    have hk : ∀ k, real t k = true ∨ c k = 0 := fun k => by
      by_cases hr : real t k = true
      · exact Or.inl hr
      right
      simp only [real, decide_eq_true_eq, not_not] at hr
      rw [hc k, hr, sub_self]
      rfl
    simp only [padOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hk 0, hk 1⟩, hk 2⟩, hk 3⟩
  have hadm : adm t (c 0) (c 1) (c 2) (c 3) = true := by
    unfold adm
    rw [hpad, Bool.true_and]
    cases hsp : facetB t
    · rfl
    cases hl : closeL t (c 0) (c 1)
    · rfl
    cases hr : closeR t (c 2) (c 3)
    · rfl
    exfalso
    simp only [closeL, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
    simp only [closeR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases hl with ⟨hl, hl1⟩ | ⟨hl, hl1⟩ <;> rcases hr with ⟨hr, hr1⟩ | ⟨hr, hr1⟩
    · obtain ⟨hxy, hc0⟩ := side_ok s t 0 2 0 hrep hsp (Or.inl ⟨rfl, rfl, rfl⟩) hl hr
      exact side s t 0 2 0 hxy hc0 x y (by have := e 0 hl1; omega) (by have := e 2 hr1; omega) h hF
    · obtain ⟨hxy, hc0⟩ := side_ok s t 0 3 1 hrep hsp (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hl hr
      exact side s t 0 3 1 hxy hc0 x y (by have := e 0 hl1; omega) (by have := e 3 hr1; omega) h hF
    · obtain ⟨hxy, hc0⟩ := side_ok s t 1 2 2 hrep hsp (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) hl hr
      exact side s t 1 2 2 hxy hc0 x y (by have := e 1 hl1; omega) (by have := e 2 hr1; omega) h hF
    · obtain ⟨hxy, hc0⟩ := side_ok s t 1 3 3 hrep hsp (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) hl hr
      exact side s t 1 3 3 hxy hc0 x y (by have := e 1 hl1; omega) (by have := e 3 hr1; omega) h hF
  have hv := rule_ok s t (c 0) (c 1) (c 2) (c 3) hrep (c3 0) (c3 1) (c3 2) (c3 3) hadm
  unfold ruleOK at hv
  simp only [Bool.or_eq_true] at hv
  rcases hv with (hv0 | hv2) | hv1
  · obtain ⟨p_idx, hp_mem, hp_ok⟩ := List.any_eq_true.1 hv0
    have hlen : p_idx < 36 := List.mem_range.1 hp_mem
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.add_eq, and_assoc] at hp_ok
    obtain ⟨hsrc, hdiN, hd0, hd1, hd2, hd3⟩ := hp_ok
    have hdi : dlv p_idx t ≤ -1 := by unfold dlv; omega
    have hd' : ∀ k, dlvN p_idx (nb t k) + 1 ≤ c k + 8 := by
      intro k; fin_cases k; exacts [hd0, hd1, hd2, hd3]
    have hdk : ∀ k, dlv p_idx (nb t k) ≤ (c k : ℤ) - 1 := fun k => by
      have := hd' k; unfold dlv; omega
    obtain ⟨ed, hmem, hs1, -, -, -, hdl⟩ := edge_of _ hlen
    rw [hdl] at hdi; simp only [hdl] at hdk
    have hs' : ed.1 = s := Fin.ext (hs1.trans hsrc)
    have ha := adj_of_mem ed hmem x y; rw [hs'] at ha
    refine ⟨_, ha, step_down _ _ ha (fun j => ?_)⟩
    have hsh := shift x y ed j; rw [hs'] at hsh; rw [hsh]
    have hst := (E_step ed hmem j).1; have hj := le_F (x, y, s) j
    by_cases hjt : j = t
    · subst hjt; omega
    by_cases hjn : ∃ k, j = nb t k
    · obtain ⟨k, rfl⟩ := hjn; have := hdk k; have := q k; omega
    push Not at hjn
    have hf := far_ok s t j hrep hjt hjn
    have := far s t j hf.1 hf.2 x y h hF; omega
  · obtain ⟨k, -, hk_ok⟩ := List.any_eq_true.1 hv2
    simp only [decide_eq_true_eq, hcv] at hk_ok
    obtain ⟨hc1, hnd⟩ := hk_ok
    have e1 := e k hc1; simp only [pot] at e1
    exact (dvd_contra x y _ _ _ _ (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _) hnd
      (by simp only [dA, dB, dC]; linear_combination e1)).elim
  · simp only [ok1, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, hcv] at hv1
    obtain ⟨k1, -, k2, -, s1, -, s2, -, ⟨hn1, hn2⟩, htri⟩ := hv1
    have hr0 : (-Ac t) * x + (-Bc t) * y + (R0c s + 1 - Cc s t) ≤ 0 := by
      have hFp : R0c s + 1 ≤ pot (x, y, s) t := by omega
      have hid : (-Ac t) * x + (-Bc t) * y + (R0c s + 1 - Cc s t) = R0c s + 1 - pot (x, y, s) t := by
        simp only [pot]; ring
      linarith
    exact (tri2_contra x y _ _ _ htri (slotV_le x y s t _ k1 s1 (hs s1 k1 hn1))
      (slotV_le x y s t _ k2 s2 (hs s2 k2 hn2)) hr0).elim

theorem far_step' (v : V) (t : Fin 10) (h : F v = pot v t) (hF : R0c v.2.2 < F v) (hrep : repB v.2.2 t = true) :
    ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  exact far_step s t x y h hF hrep

def sym_ok_dec : PLift ((∀ e ∈ E, (piS e.1, piS e.2.1, (-1) * e.2.2.1 + 0 * e.2.2.2 + tauX e.2.1 - tauX e.1,
      0 * e.2.2.1 + (-1) * e.2.2.2 + tauY e.2.1 - tauY e.1) ∈ E) ∧
    (∀ s, piS (piS s) = s ∧ (-1) * tauX s + 0 * tauY s + tauX (piS s) = 0 ∧
      0 * tauX s + (-1) * tauY s + tauY (piS s) = 0 ∧ R0c (piS s) = R0c s ∧
      (repC s = true ∨ repC (piS s) = true)) ∧
    (∀ t, rhoP (rhoP t) = t ∧ Ac (rhoP t) * (-1) + Bc (rhoP t) * 0 = Ac t ∧
      Ac (rhoP t) * 0 + Bc (rhoP t) * (-1) = Bc t) ∧
    (∀ s t, Ac (rhoP t) * tauX s + Bc (rhoP t) * tauY s + Cc (piS s) (rhoP t) = Cc s t ∧
      (repB s t = true ∨ repB (piS s) (rhoP t) = true)) ∧
    sig v0 = v0) := ⟨by
  decide +kernel⟩

theorem sym_ok : (∀ e ∈ E, (piS e.1, piS e.2.1, (-1) * e.2.2.1 + 0 * e.2.2.2 + tauX e.2.1 - tauX e.1,
      0 * e.2.2.1 + (-1) * e.2.2.2 + tauY e.2.1 - tauY e.1) ∈ E) ∧
    (∀ s, piS (piS s) = s ∧ (-1) * tauX s + 0 * tauY s + tauX (piS s) = 0 ∧
      0 * tauX s + (-1) * tauY s + tauY (piS s) = 0 ∧ R0c (piS s) = R0c s ∧
      (repC s = true ∨ repC (piS s) = true)) ∧
    (∀ t, rhoP (rhoP t) = t ∧ Ac (rhoP t) * (-1) + Bc (rhoP t) * 0 = Ac t ∧
      Ac (rhoP t) * 0 + Bc (rhoP t) * (-1) = Bc t) ∧
    (∀ s t, Ac (rhoP t) * tauX s + Bc (rhoP t) * tauY s + Cc (piS s) (rhoP t) = Cc s t ∧
      (repB s t = true ∨ repB (piS s) (rhoP t) = true)) ∧
    sig v0 = v0 := sym_ok_dec.down

theorem sig_sig (v : V) : sig (sig v) = v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨h1, h2, h3, -, -⟩ := sym_ok.2.1 s
  simp only [sig, Prod.mk.injEq]
  exact ⟨by linear_combination h2, by linear_combination h3, h1⟩

theorem sig_inj {u w : V} (h : sig u = sig w) : u = w := by
  rw [← sig_sig u, ← sig_sig w, h]

theorem sig_adj (u w : V) (h : G.Adj u w) : G.Adj (sig u) (sig w) := by
  rw [G, SimpleGraph.fromRel_adj] at h ⊢
  obtain ⟨hne, h | h⟩ := h
  · refine ⟨fun e => hne (sig_inj e), Or.inl ?_⟩
    obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := u
    obtain ⟨x', y', s'⟩ := w
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    exact ⟨_, sym_ok.1 e he, rfl, rfl, by simp only [sig]; ring, by simp only [sig]; ring⟩
  · refine ⟨fun e => hne (sig_inj e), Or.inr ?_⟩
    obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := w
    obtain ⟨x', y', s'⟩ := u
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    exact ⟨_, sym_ok.1 e he, rfl, rfl, by simp only [sig]; ring, by simp only [sig]; ring⟩

theorem sig_pot (v : V) (t : Fin 10) : pot (sig v) (rhoP t) = pot v t := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨-, ha, hb⟩ := sym_ok.2.2.1 t
  obtain ⟨hc, -⟩ := sym_ok.2.2.2.1 s t
  simp only [pot, sig]
  linear_combination x * ha + y * hb + hc

theorem sig_F (v : V) : F (sig v) = F v := by
  apply le_antisymm
  · apply F_le_all
    intro t
    have h := sig_pot v (rhoP t)
    rw [(sym_ok.2.2.1 t).1] at h
    rw [h]
    exact le_F v (rhoP t)
  · apply F_le_all
    intro t
    rw [← sig_pot v t]
    exact le_F (sig v) (rhoP t)

theorem far_desc (v : V) (hF : R0c v.2.2 < F v) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨t, ht⟩ := exists_F (x, y, s)
  rcases (sym_ok.2.2.2.1 s t).2 with hr | hr
  · exact far_step s t x y ht hF hr
  · obtain ⟨w, hw, he⟩ := far_step' (sig (x, y, s)) (rhoP t) (by rw [sig_F, sig_pot]; exact ht)
      (by rw [sig_F]; show R0c (piS s) < F (x, y, s); rw [(sym_ok.2.1 s).2.2.2.1]; exact hF) hr
    refine ⟨sig w, ?_, ?_⟩
    · have := sig_adj _ _ hw
      rwa [sig_sig] at this
    · rw [sig_F]
      rw [sig_F] at he
      exact he

theorem farkas_ub (x y : ℤ) (s : Fin 8) (a1 a2 a3 : Fin 10) (t l1 l2 l3 px py q lq : ℤ)
    (hc : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ lq ∧
      l1 * Ac a1 + l2 * Ac a2 + l3 * Ac a3 + lq * px = 0 ∧
      l1 * Bc a1 + l2 * Bc a2 + l3 * Bc a3 + lq * py = 0 ∧
      0 < l1 * (Cc s a1 - t) + l2 * (Cc s a2 - t) + l3 * (Cc s a3 - t) + lq * q)
    (h1 : pot (x, y, s) a1 ≤ t) (h2 : pot (x, y, s) a2 ≤ t) (h3 : pot (x, y, s) a3 ≤ t)
    (h4 : px * x + py * y + q ≤ 0) : False := by
  obtain ⟨hl1, hl2, hl3, hlq, hx, hy, hk⟩ := hc
  have e1 := mul_le_mul_of_nonneg_left h1 hl1
  have e2 := mul_le_mul_of_nonneg_left h2 hl2
  have e3 := mul_le_mul_of_nonneg_left h3 hl3
  have e4 := mul_le_mul_of_nonneg_left h4 hlq
  have hx' : (l1 * Ac a1 + l2 * Ac a2 + l3 * Ac a3 + lq * px) * x = 0 := by rw [hx, zero_mul]
  have hy' : (l1 * Bc a1 + l2 * Bc a2 + l3 * Bc a3 + lq * py) * y = 0 := by rw [hy, zero_mul]
  simp only [pot] at e1 e2 e3
  nlinarith [e1, e2, e3, e4, hx', hy', hk]

def BXn (s : Fin 8) : ℕ := tgetN 11950885 3 s.val

def BYn (s : Fin 8) : ℕ := tgetN 4793418 3 s.val

theorem nb_c0 : ∀ s : Fin 8, 0 < 2 * (Cc s 0 - (R0c s)) + 3 * (Cc s 9 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 10 * ((BXn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c0 : ∀ s : Fin 8, 0 < 2 * (Cc s 2 - (2)) + 5 * (Cc s 9 - (2)) + 0 * (Cc s 0 - (2)) + 10 * (2) := by
  decide +kernel

theorem nb_c1 : ∀ s : Fin 8, 0 < 3 * (Cc s 4 - (R0c s)) + 2 * (Cc s 5 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 10 * ((BXn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c1 : ∀ s : Fin 8, 0 < 4 * (Cc s 4 - (2)) + 2 * (Cc s 6 - (2)) + 0 * (Cc s 0 - (2)) + 10 * (2) := by
  decide +kernel

theorem nb_c2 : ∀ s : Fin 8, 0 < 1 * (Cc s 2 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 5 * ((BYn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c2 : ∀ s : Fin 8, 0 < 2 * (Cc s 3 - (2)) + 1 * (Cc s 9 - (2)) + 0 * (Cc s 0 - (2)) + 6 * (2) := by
  decide +kernel

theorem nb_c3 : ∀ s : Fin 8, 0 < 1 * (Cc s 7 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 5 * ((BYn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c3 : ∀ s : Fin 8, 0 < 1 * (Cc s 7 - (2)) + 0 * (Cc s 0 - (2)) + 0 * (Cc s 0 - (2)) + 5 * (2) := by
  decide +kernel

theorem nn_c : ∀ s : Fin 8, 0 < 2 * (Cc s 4 - (-1)) + 2 * (Cc s 9 - (-1)) + 0 * (Cc s 0 - (-1)) + 0 * (0) := by
  decide +kernel

theorem near_box (x y : ℤ) (s : Fin 8) (hF : F (x, y, s) ≤ R0c s) :
    -(BXn s : ℤ) ≤ x ∧ x ≤ BXn s ∧ -(BYn s : ℤ) ≤ y ∧ y ≤ BYn s := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 0 9 0 (R0c s) 2 3 0 (1) (0) ((BXn s : ℤ) + 1) 10 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 4 5 0 (R0c s) 3 2 0 (-1) (0) ((BXn s : ℤ) + 1) 10 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 2 0 0 (R0c s) 1 0 0 (0) (1) ((BYn s : ℤ) + 1) 5 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 7 0 0 (R0c s) 1 0 0 (0) (-1) ((BYn s : ℤ) + 1) 5 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c3 s⟩ (u _) (u _) (u _) (by omega)

theorem small_box (x y : ℤ) (s : Fin 8) (hF : F (x, y, s) ≤ 2) :
    -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 2 9 0 (2) 2 5 0 (1) (0) (2) 10 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 4 6 0 (2) 4 2 0 (-1) (0) (2) 10 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 3 9 0 (2) 2 1 0 (0) (1) (2) 6 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 7 0 0 (2) 1 0 0 (0) (-1) (2) 5 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c3 s⟩ (u _) (u _) (u _) (by omega)

theorem F_nonneg (v : V) : 0 ≤ F v := by
  obtain ⟨x, y, s⟩ := v
  by_contra hc
  have u := fun k => (le_F (x, y, s) k).trans (show F (x, y, s) ≤ -1 by omega)
  exact farkas_ub x y s 4 9 0 (-1) 2 2 0 (0) (0) (0) 0 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nn_c s⟩ (u _) (u _) (u _) (by norm_num)

def O : List (V × ℤ) :=
  [((0, 0, 2), 0)]

def obox (x y : ℤ) : Bool := decide (0 ≤ x ∧ x ≤ 0 ∧ 0 ≤ y ∧ y ≤ 0)

def fv (v : V) : ℤ :=
  if obox v.1 v.2.1 then ((O.find? fun o => decide (o.1 = v)).map Prod.snd).getD (F v) else F v

theorem fv_out (x y : ℤ) (s : Fin 8) (h : ¬ obox x y = true) : fv (x, y, s) = F (x, y, s) := by
  unfold fv
  rw [if_neg h]

theorem fv_of (v : V) (h : ∀ o ∈ O, o.1 ≠ v) : fv v = F v := by
  have hn : O.find? (fun o => decide (o.1 = v)) = none := by
    rw [List.find?_eq_none]
    intro o ho
    simpa using h o ho
  unfold fv
  split_ifs
  · simp [hn]
  · rfl

def OokB (o : V × ℤ) : Bool :=
  decide (F o.1 < 2 ∧ 0 ≤ fv o.1 ∧ fv o.1 < 2) && E.all fun e =>
    (!decide (e.1 = o.1.2.2) || decide (fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) + 1)) &&
    (!decide (e.2.1 = o.1.2.2) || decide (fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) + 1))

def Ook (k : ℕ) : Bool := OokB (O.getD k ((0, 0, 0), 0))

def Ook0_dec : PLift (Ook 0 = true) := ⟨by
  decide +kernel⟩

theorem Ook_all (k : Fin 1) : Ook k = true := by
  fin_cases k
  exacts [Ook0_dec.down]

theorem O_len : O.length = 1 := by
  decide +kernel

theorem O_ok : ∀ o ∈ O, F o.1 < 2 ∧ 0 ≤ fv o.1 ∧ fv o.1 < 2 ∧ ∀ e ∈ E,
    (e.1 = o.1.2.2 → fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) + 1) ∧
    (e.2.1 = o.1.2.2 → fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) + 1) := by
  intro o ho
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
  have h := Ook_all ⟨i, O_len ▸ hi⟩
  change Ook i = true at h
  unfold Ook OokB at h
  rw [List.getD_eq_getElem _ _ hi] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    List.all_eq_true] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, fun e he => ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · exact (h4 e he).1.resolve_left (not_not.2 hc)
  · exact (h4 e he).2.resolve_left (not_not.2 hc)

theorem adj_cases (u w : V) (h : G.Adj u w) : ∃ e ∈ E,
    (e.1 = u.2.2 ∧ w = (u.1 + e.2.2.1, u.2.1 + e.2.2.2, e.2.1)) ∨
    (e.2.1 = u.2.2 ∧ w = (u.1 - e.2.2.1, u.2.1 - e.2.2.2, e.1)) := by
  rw [G, SimpleGraph.fromRel_adj] at h
  obtain ⟨x, y, s⟩ := u
  obtain ⟨x', y', s'⟩ := w
  obtain ⟨-, ⟨e, he, h1, h2, h3, h4⟩ | ⟨e, he, h1, h2, h3, h4⟩⟩ := h
  · simp only at h1 h2 h3 h4
    exact ⟨e, he, Or.inl ⟨h1.symm, by rw [h2, h3, h4]⟩⟩
  · simp only at h1 h2 h3 h4
    refine ⟨e, he, Or.inr ⟨h2.symm, ?_⟩⟩
    rw [h1, h3, h4]
    simp

theorem lip_fv (u w : V) (h : G.Adj u w) : fv w ≤ fv u + 1 := by
  by_cases hu : ∃ o ∈ O, o.1 = u
  · obtain ⟨o, ho, rfl⟩ := hu
    obtain ⟨-, -, -, hO⟩ := O_ok o ho
    obtain ⟨e, he, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ := adj_cases o.1 w h
    · exact ((hO e he).1 h1).1
    · exact ((hO e he).2 h1).1
  by_cases hw : ∃ o ∈ O, o.1 = w
  · obtain ⟨o, ho, rfl⟩ := hw
    obtain ⟨-, -, -, hO⟩ := O_ok o ho
    obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := adj_cases o.1 u h.symm
    · rw [h2]
      exact ((hO e he).1 h1).2
    · rw [h2]
      exact ((hO e he).2 h1).2
  push Not at hu hw
  rw [fv_of u hu, fv_of w hw]
  exact lip u w h

theorem fv_nonneg (v : V) : 0 ≤ fv v := by
  by_cases hv : ∃ o ∈ O, o.1 = v
  · obtain ⟨o, ho, rfl⟩ := hv
    exact (O_ok o ho).2.1
  push Not at hv
  rw [fv_of v hv]
  exact F_nonneg v

def R0c_ge_dec : PLift (∀ s, 2 ≤ R0c s) := ⟨by
  decide +kernel⟩

theorem R0c_ge : ∀ s, 2 ≤ R0c s := R0c_ge_dec.down

def apN (i : Fin 10) : ℕ := tgetN 336384 3 i.val

def amN (i : Fin 10) : ℕ := tgetN 285212682 3 i.val

def bpN (i : Fin 10) : ℕ := tgetN 347176960 3 i.val

def bmN (i : Fin 10) : ℕ := tgetN 10595 3 i.val

def kpN (s : Fin 8) (i : Fin 10) : ℕ := tgetN 645562469616660143829863165087580464037348834864186751414023369894556383151300637316868721453274119292038437927852813810 5 (Nat.add (Nat.mul s.val 10) i.val)

def kmN (s : Fin 8) (i : Fin 10) : ℕ := tgetN 3180499926926057776938863020076943396343480477763133183050103941951073905637736312256345023368715631516807456468500480 5 (Nat.add (Nat.mul s.val 10) i.val)

def pqOK : Bool :=
  (List.finRange 10).all fun i => decide ((apN i : ℤ) - amN i = Ac i ∧ (bpN i : ℤ) - bmN i = Bc i) &&
    (List.finRange 8).all fun s => decide ((kpN s i : ℤ) - kmN s i = Cc s i - Ac i * BXn s - Bc i * BYn s)

def pq_ok_dec : PLift (pqOK = true) := ⟨by
  decide +kernel⟩

theorem pq_ok : pqOK = true := pq_ok_dec.down

def potP (s : Fin 8) (a b : ℕ) (i : Fin 10) : ℕ :=
  Nat.add (Nat.add (Nat.mul (apN i) a) (Nat.mul (bpN i) b)) (kpN s i)

def potQ (s : Fin 8) (a b : ℕ) (i : Fin 10) : ℕ :=
  Nat.add (Nat.add (Nat.mul (amN i) a) (Nat.mul (bmN i) b)) (kmN s i)

theorem potPQ_val (s : Fin 8) (a b : ℕ) (i : Fin 10) :
    (potP s a b i : ℤ) - potQ s a b i = pot ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s) i := by
  have h := pq_ok
  unfold pqOK at h
  simp only [List.all_eq_true, List.mem_finRange, Bool.and_eq_true, decide_eq_true_eq, forall_const] at h
  obtain ⟨⟨hA, hB⟩, hK⟩ := h i
  have hK' := hK s
  simp only [potP, potQ, pot, Nat.add_eq, Nat.mul_eq]
  push_cast
  linear_combination (a : ℤ) * hA + (b : ℤ) * hB + hK'

def pmax (p q : ℕ × ℕ) : ℕ × ℕ := cond (Nat.ble (Nat.add p.1 q.2) (Nat.add q.1 p.2)) q p

theorem pmax_val (p q : ℕ × ℕ) :
    ((pmax p q).1 : ℤ) - (pmax p q).2 = max ((p.1 : ℤ) - p.2) ((q.1 : ℤ) - q.2) := by
  unfold pmax
  cases h : Nat.ble (Nat.add p.1 q.2) (Nat.add q.1 p.2)
  · have h' : ¬ Nat.add p.1 q.2 ≤ Nat.add q.1 p.2 := fun hc =>
      absurd (Nat.ble_eq_true_of_le hc) (by rw [h]; decide)
    simp only [cond_false, Nat.add_eq] at h' ⊢
    omega
  · have h' := Nat.le_of_ble_eq_true h
    simp only [cond_true, Nat.add_eq] at h' ⊢
    omega

def FP (s : Fin 8) (a b : ℕ) : ℕ × ℕ :=
  pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax ((potP s a b 0, potQ s a b 0)) (potP s a b 1, potQ s a b 1)) (potP s a b 2, potQ s a b 2)) (potP s a b 3, potQ s a b 3)) (potP s a b 4, potQ s a b 4)) (potP s a b 5, potQ s a b 5)) (potP s a b 6, potQ s a b 6)) (potP s a b 7, potQ s a b 7)) (potP s a b 8, potQ s a b 8)) (potP s a b 9, potQ s a b 9)

def FPn (s : Fin 8) (a b p : ℕ) : ℕ × ℕ :=
  pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax ((Nat.add (potP s a b 0) (dlvN p 0), Nat.add (potQ s a b 0) 8)) (Nat.add (potP s a b 1) (dlvN p 1), Nat.add (potQ s a b 1) 8)) (Nat.add (potP s a b 2) (dlvN p 2), Nat.add (potQ s a b 2) 8)) (Nat.add (potP s a b 3) (dlvN p 3), Nat.add (potQ s a b 3) 8)) (Nat.add (potP s a b 4) (dlvN p 4), Nat.add (potQ s a b 4) 8)) (Nat.add (potP s a b 5) (dlvN p 5), Nat.add (potQ s a b 5) 8)) (Nat.add (potP s a b 6) (dlvN p 6), Nat.add (potQ s a b 6) 8)) (Nat.add (potP s a b 7) (dlvN p 7), Nat.add (potQ s a b 7) 8)) (Nat.add (potP s a b 8) (dlvN p 8), Nat.add (potQ s a b 8) 8)) (Nat.add (potP s a b 9) (dlvN p 9), Nat.add (potQ s a b 9) 8)

theorem FP_val (s : Fin 8) (a b : ℕ) :
    ((FP s a b).1 : ℤ) - (FP s a b).2 = F ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s) := by
  simp only [FP, F, pmax_val, potPQ_val]

theorem FPn_val (s : Fin 8) (a b p : ℕ) (hp : p < 36) (hs : srcv p = s.val) :
    ((FPn s a b p).1 : ℤ) - (FPn s a b p).2 = F ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p) := by
  obtain ⟨e, -, h1, h2, h3, h4, h5⟩ := edge_of p hp
  have hs' : e.1 = s := Fin.ext (h1.trans hs)
  have ht' : e.2.1 = tgtF p := Fin.ext (by
    show e.2.1.val = tgtv p % 8
    rw [← h2, Nat.mod_eq_of_lt e.2.1.isLt])
  have key : ∀ i, ((Nat.add (potP s a b i) (dlvN p i) : ℕ) : ℤ) - (Nat.add (potQ s a b i) 8 : ℕ) =
      pot ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p) i := by
    intro i
    have hsh := shift ((a : ℤ) - BXn s) ((b : ℤ) - BYn s) e i
    rw [hs', ht', h3, h4] at hsh
    rw [hsh, ← potPQ_val, ← h5 i]
    simp only [dlv, Nat.add_eq]
    push_cast
    ring
  simp only [FPn, F, pmax_val, key]

def fvN (s : Fin 8) (a b : ℕ) : ℤ :=
  if obox ((a : ℤ) - BXn s) ((b : ℤ) - BYn s) then fv ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s)
  else Int.subNatNat (FP s a b).1 (FP s a b).2

def fvNn (s : Fin 8) (a b p : ℕ) : ℤ :=
  if obox ((a : ℤ) - BXn s + dxv p) ((b : ℤ) - BYn s + dyv p) then
    fv ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p)
  else Int.subNatNat (FPn s a b p).1 (FPn s a b p).2

theorem fvN_eq (s : Fin 8) (a b : ℕ) : fvN s a b = fv ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s) := by
  unfold fvN
  split_ifs with h
  · rfl
  · rw [fv_out _ _ _ h, ← FP_val, Int.subNatNat_eq_coe]

theorem fvNn_eq (s : Fin 8) (a b p : ℕ) (hp : p < 36) (hs : srcv p = s.val) :
    fvNn s a b p = fv ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p) := by
  unfold fvNn
  split_ifs with h
  · rfl
  · rw [fv_out _ _ _ h, ← FPn_val s a b p hp hs, Int.subNatNat_eq_coe]

def nearT (s : ℕ) : ℕ :=
  match s with
  | 0 => 8343700361604621137282715972641684300964016806297782810113710114233040670083358542183085899776
  | 1 => 7136266116894512931915452922187245833414508544
  | 2 => 12845279012803386761481400005146288476995453568
  | 3 => 1694814034932162199880202996681486133431268466713966424910552828757173893862162048024957739776
  | 4 => 2216295284220426608382389731251121245421210375729353074096422426856652814585472564962174959616
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def nearE (s : Fin 8) (a b : ℕ) : ℕ := tgetN (nearT s.val) 6 (a * (2 * BYn s + 1) + b)

def nearOK (s : Fin 8) : Bool :=
  !repC s || (List.range (2 * BXn s + 1)).all fun a => (List.range (2 * BYn s + 1)).all fun b =>
    Nat.blt (Nat.add (R0N s) (FP s a b).2) (FP s a b).1 ||
      (Nat.beq a (BXn s) && Nat.beq b (BYn s) && Nat.beq s.val 2) ||
      (Nat.blt (nearE s a b) 36 && Nat.beq (srcv (nearE s a b)) s.val &&
        decide (fvNn s a b (nearE s a b) + 1 = fvN s a b))

def nearOK0_dec : PLift (nearOK 0 = true) := ⟨by
  decide +kernel⟩

def nearOK1_dec : PLift (nearOK 1 = true) := ⟨by
  decide +kernel⟩

def nearOK2_dec : PLift (nearOK 2 = true) := ⟨by
  decide +kernel⟩

def nearOK3_dec : PLift (nearOK 3 = true) := ⟨by
  decide +kernel⟩

def nearOK4_dec : PLift (nearOK 4 = true) := ⟨by
  decide +kernel⟩

def nearOK5_dec : PLift (nearOK 5 = true) := ⟨by
  decide +kernel⟩

def nearOK6_dec : PLift (nearOK 6 = true) := ⟨by
  decide +kernel⟩

def nearOK7_dec : PLift (nearOK 7 = true) := ⟨by
  decide +kernel⟩

theorem nearOK_all (k : Fin 8) : nearOK k = true := by
  fin_cases k
  exacts [nearOK0_dec.down, nearOK1_dec.down, nearOK2_dec.down, nearOK3_dec.down, nearOK4_dec.down, nearOK5_dec.down, nearOK6_dec.down, nearOK7_dec.down]

theorem near_desc_rep (v : V) (hF : F v ≤ R0c v.2.2) (hv : v ≠ v0) (hrep : repC v.2.2 = true) :
    ∃ w, G.Adj v w ∧ fv w + 1 = fv v := by
  obtain ⟨x, y, s⟩ := v
  change F (x, y, s) ≤ R0c s at hF
  change repC s = true at hrep
  obtain ⟨hx1, hx2, hy1, hy2⟩ := near_box x y s hF
  have h1 := nearOK_all s
  unfold nearOK at h1
  rw [hrep] at h1
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range] at h1
  have h' := h1 (x + BXn s).toNat (by omega) (y + BYn s).toNat (by omega)
  have ex : (((x + BXn s).toNat : ℕ) : ℤ) - BXn s = x := by omega
  have ey : (((y + BYn s).toNat : ℕ) : ℤ) - BYn s = y := by omega
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq, Nat.beq_eq, Nat.add_eq] at h'
  rcases h' with (h2 | ⟨⟨h2, h3⟩, h4⟩) | ⟨⟨hlt, hs⟩, hfe⟩
  · have hv' := FP_val s (x + BXn s).toNat (y + BYn s).toNat
    rw [ex, ey] at hv'
    have hr : R0c s = (R0N s : ℤ) := rfl
    omega
  · exfalso
    apply hv
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    have hs0 : s = 2 := Fin.ext h4
    rw [hx0, hy0, hs0]
    rfl
  · rw [fvNn_eq _ _ _ _ hlt hs, fvN_eq, ex, ey] at hfe
    obtain ⟨e, hmem, h1, h2, h3, h4, -⟩ := edge_of _ hlt
    have ha := adj_of_mem e hmem x y
    have hs' : e.1 = s := Fin.ext (h1.trans hs)
    have ht' : e.2.1 = tgtF (nearE s (x + BXn s).toNat (y + BYn s).toNat) := Fin.ext (by
      show e.2.1.val = tgtv (nearE s (x + BXn s).toNat (y + BYn s).toNat) % 8
      rw [← h2, Nat.mod_eq_of_lt e.2.1.isLt])
    rw [hs', ht', h3, h4] at ha
    exact ⟨_, ha, hfe⟩

def symOk (k : ℕ) : Bool :=
  O.any (fun o' => decide (o'.1 = sig (O.getD k ((0, 0, 0), 0)).1)) &&
    decide (fv (sig (O.getD k ((0, 0, 0), 0)).1) = fv (O.getD k ((0, 0, 0), 0)).1)

def symOk0_dec : PLift (symOk 0 = true) := ⟨by
  decide +kernel⟩

theorem symOk_all (k : Fin 1) : symOk k = true := by
  fin_cases k
  exacts [symOk0_dec.down]

theorem sym_O : ∀ o ∈ O, (∃ o' ∈ O, o'.1 = sig o.1) ∧ fv (sig o.1) = fv o.1 := by
  intro o ho
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
  have h := symOk_all ⟨i, O_len ▸ hi⟩
  change symOk i = true at h
  unfold symOk at h
  rw [List.getD_eq_getElem _ _ hi] at h
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  exact h

theorem sig_fv (v : V) : fv (sig v) = fv v := by
  by_cases hv : ∃ o ∈ O, o.1 = v
  · obtain ⟨o, ho, rfl⟩ := hv
    exact (sym_O o ho).2
  push Not at hv
  have hs : ∀ o ∈ O, o.1 ≠ sig v := by
    intro o ho he
    obtain ⟨o', ho', he'⟩ := (sym_O o ho).1
    apply hv o' ho'
    rw [he', he, sig_sig]
  rw [fv_of _ hs, fv_of _ hv, sig_F]

theorem near_desc (v : V) (hF : F v ≤ R0c v.2.2) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ fv w + 1 = fv v := by
  rcases (sym_ok.2.1 v.2.2).2.2.2.2 with hr | hr
  · exact near_desc_rep v hF hv hr
  · have hu : F (sig v) ≤ R0c (sig v).2.2 := by
      rw [sig_F]
      show F v ≤ R0c (piS v.2.2)
      rw [(sym_ok.2.1 v.2.2).2.2.2.1]
      exact hF
    have huv : sig v ≠ v0 := fun h => hv (by rw [← sig_sig v, h, sym_ok.2.2.2.2])
    obtain ⟨w, hw, he⟩ := near_desc_rep (sig v) hu huv hr
    refine ⟨sig w, ?_, ?_⟩
    · have := sig_adj _ _ hw
      rwa [sig_sig] at this
    · rw [sig_fv]
      rw [sig_fv] at he
      exact he

theorem desc (v : V) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ fv w + 1 = fv v := by
  by_cases hF : F v ≤ R0c v.2.2
  · exact near_desc v hF hv
  have hge := R0c_ge v.2.2
  have hvO : ∀ o ∈ O, o.1 ≠ v := fun o ho he => by
    have := (O_ok o ho).1
    rw [he] at this
    omega
  obtain ⟨w, hw, he⟩ := far_desc v (by omega)
  have hwO : ∀ o ∈ O, o.1 ≠ w := fun o ho hw' => by
    have := (O_ok o ho).1
    rw [hw'] at this
    omega
  exact ⟨w, hw, by rw [fv_of v hvO, fv_of w hwO]; exact he⟩

theorem dist_eq_of_potential {W : Type*} (H : SimpleGraph W) (w0 : W) (f : W → ℕ)
    (h0 : f w0 = 0) (hlip : ∀ u w, H.Adj u w → f w ≤ f u + 1)
    (hdesc : ∀ v, v ≠ w0 → ∃ w, H.Adj v w ∧ f w + 1 = f v) (v : W) :
    H.dist w0 v = f v := by
  have up : ∀ n, ∀ v, f v = n → ∃ p : H.Walk w0 v, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro v hv
      by_cases hv0 : v = w0
      · subst hv0
        exact ⟨SimpleGraph.Walk.nil, rfl⟩
      · obtain ⟨w, -, hw⟩ := hdesc v hv0
        omega
    | succ n ih =>
      intro v hv
      have hv0 : v ≠ w0 := by
        rintro rfl
        omega
      obtain ⟨w, hvw, hw⟩ := hdesc v hv0
      obtain ⟨p, hp⟩ := ih w (by omega)
      exact ⟨p.concat hvw.symm, by rw [SimpleGraph.Walk.length_concat, hp]⟩
  have low : ∀ (u : W) (p : H.Walk u v), f v ≤ f u + p.length := by
    intro u p
    induction p with
    | nil => simp
    | cons h p ih =>
      rw [SimpleGraph.Walk.length_cons]
      have := hlip _ _ h
      omega
  obtain ⟨p, hp⟩ := up (f v) v rfl
  apply le_antisymm
  · exact (H.dist_le p).trans hp.le
  · obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (G := H) ⟨p⟩
    have := low w0 q
    omega

theorem dist_eq (v : V) : G.dist v0 v = (fv v).toNat := by
  apply dist_eq_of_potential G v0 (fun v => (fv v).toNat)
  · show (fv v0).toNat = 0
    decide +kernel
  · intro u w h
    have := lip_fv u w h
    have := fv_nonneg w
    have := fv_nonneg u
    show (fv w).toNat ≤ (fv u).toNat + 1
    omega
  · intro v hv
    obtain ⟨w, hw, he⟩ := desc v hv
    refine ⟨w, hw, ?_⟩
    have := fv_nonneg w
    show (fv w).toNat + 1 = (fv v).toNat
    omega

theorem dist_eq_F (v : V) (hv : ∀ o ∈ O, o.1 ≠ v) : G.dist v0 v = (F v).toNat := by
  rw [dist_eq v, fv_of v hv]

theorem a_eq_F (n : ℕ) (hn : 2 ≤ n) : a n = Set.ncard {v : V | (F v).toNat = n} := by
  unfold a
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  rw [dist_eq v]
  by_cases hv : ∃ o ∈ O, o.1 = v
  · obtain ⟨o, ho, rfl⟩ := hv
    obtain ⟨h1, h2, h3, -⟩ := O_ok o ho
    omega
  push Not at hv
  rw [fv_of v hv]

def boxS (s : Fin 8) : Finset V :=
  (Finset.range 3 ×ˢ Finset.range 3).map
    ⟨fun p => ((p.1 : ℤ) - 1, (p.2 : ℤ) - 1, s), fun a b h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)⟩

theorem boxS_cls (s : Fin 8) (v : V) (h : v ∈ boxS s) : v.2.2 = s := by
  rw [boxS, Finset.mem_map] at h
  obtain ⟨p, -, rfl⟩ := h
  rfl

theorem mem_boxS (v : V) (h : (fv v).toNat ≤ 2) : v ∈ boxS v.2.2 := by
  obtain ⟨x, y, s⟩ := v
  have hb : F (x, y, s) ≤ 2 := by
    by_cases hv : ∃ o ∈ O, o.1 = (x, y, s)
    · obtain ⟨o, ho, he⟩ := hv
      have := (O_ok o ho).1
      rw [he] at this
      omega
    push Not at hv
    rw [fv_of _ hv] at h
    have := F_nonneg (x, y, s)
    omega
  obtain ⟨h1, h2, h3, h4⟩ := small_box x y s hb
  rw [boxS, Finset.mem_map]
  refine ⟨((x + 1).toNat, (y + 1).toNat), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range]
    omega
  · show ((((x + 1).toNat : ℕ) : ℤ) - 1, (((y + 1).toNat : ℕ) : ℤ) - 1, s) = (x, y, s)
    rw [Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨by omega, by omega, rfl⟩

theorem a_small (n : ℕ) (hn : n ≤ 2) : a n = ∑ s : Fin 8, ((boxS s).filter fun v => (fv v).toNat = n).card := by
  have hd : ((Finset.univ : Finset (Fin 8)) : Set (Fin 8)).PairwiseDisjoint
      fun s => (boxS s).filter fun v => (fv v).toNat = n := by
    intro s _ t _ hst
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact hst ((boxS_cls s v (Finset.mem_filter.1 hv).1).symm.trans (boxS_cls t v (Finset.mem_filter.1 hv').1))
  rw [← Finset.card_biUnion hd]
  unfold a
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  rw [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_biUnion, dist_eq v]
  constructor
  · intro h
    exact ⟨v.2.2, Finset.mem_univ _, Finset.mem_filter.2 ⟨mem_boxS v (by omega), h⟩⟩
  · rintro ⟨s, -, hs⟩
    exact (Finset.mem_filter.1 hs).2

def smallT (s : Fin 8) (n : ℕ) : ℕ := tgetN 4194692 2 (Nat.add (Nat.mul s.val 2) n)

def smallOK (s : Fin 8) : Bool :=
  (List.range 2).all fun n => decide (((boxS s).filter fun v => (fv v).toNat = n).card = smallT s n)

def smallOK0_dec : PLift (smallOK 0 = true) := ⟨by
  decide +kernel⟩

def smallOK1_dec : PLift (smallOK 1 = true) := ⟨by
  decide +kernel⟩

def smallOK2_dec : PLift (smallOK 2 = true) := ⟨by
  decide +kernel⟩

def smallOK3_dec : PLift (smallOK 3 = true) := ⟨by
  decide +kernel⟩

def smallOK4_dec : PLift (smallOK 4 = true) := ⟨by
  decide +kernel⟩

def smallOK5_dec : PLift (smallOK 5 = true) := ⟨by
  decide +kernel⟩

def smallOK6_dec : PLift (smallOK 6 = true) := ⟨by
  decide +kernel⟩

def smallOK7_dec : PLift (smallOK 7 = true) := ⟨by
  decide +kernel⟩

theorem smallOK_all (k : Fin 8) : smallOK k = true := by
  fin_cases k
  exacts [smallOK0_dec.down, smallOK1_dec.down, smallOK2_dec.down, smallOK3_dec.down, smallOK4_dec.down, smallOK5_dec.down, smallOK6_dec.down, smallOK7_dec.down]

theorem small_vals : (List.range 2).map a = [1, 4] := by
  have hc : ∀ n ∈ List.range 2, a n = ∑ s : Fin 8, smallT s n := by
    intro n hn
    rw [List.mem_range] at hn
    rw [a_small n (by omega)]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have h := smallOK_all s
    unfold smallOK at h
    rw [List.all_eq_true] at h
    exact of_decide_eq_true (h n (List.mem_range.2 hn))
  rw [List.map_congr_left hc]
  decide +kernel


namespace Count

def ctabN (T B k : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul B k)) (Nat.pow 2 B)

noncomputable def allR (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun k acc => f k && acc) n

theorem allR_iff (n : ℕ) (f : ℕ → Bool) : allR n f = true ↔ ∀ k, k < n → f k = true := by
  induction n with
  | zero => exact ⟨fun _ k hk => absurd hk (Nat.not_lt_zero k), fun _ => rfl⟩
  | succ n ih =>
    show (f n && allR n f) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
      · exact h2 k h
      · exact h ▸ h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun k hk => h k (Nat.lt_succ_of_lt hk)⟩

noncomputable def sumR (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun k acc => Nat.add (f k) acc) n

theorem sumR_eq (n : ℕ) (f : ℕ → ℕ) : sumR n f = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Nat.add (f n) (sumR n f) = _
    rw [Finset.sum_range_succ, ← ih, Nat.add_eq, Nat.add_comm]

noncomputable def maxR (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun k acc => cond (Nat.ble (f k) acc) acc (f k)) n

theorem maxR_succ (n : ℕ) (f : ℕ → ℕ) : maxR (n + 1) f = max (f n) (maxR n f) := by
  show cond (Nat.ble (f n) (maxR n f)) (maxR n f) (f n) = _
  cases hb : Nat.ble (f n) (maxR n f)
  · have h : ¬ f n ≤ maxR n f := fun h => by
      rw [Nat.ble_eq_true_of_le h] at hb
      exact Bool.noConfusion hb
    exact (max_eq_left (not_le.mp h).le).symm
  · exact (max_eq_right (Nat.le_of_ble_eq_true hb)).symm

theorem maxR_le (n : ℕ) (f : ℕ → ℕ) (c : ℕ) (h : ∀ k, k < n → f k ≤ c) : maxR n f ≤ c := by
  induction n with
  | zero => exact Nat.zero_le c
  | succ n ih =>
    rw [maxR_succ]
    exact max_le (h n (Nat.lt_succ_self n)) (ih (fun k hk => h k (Nat.lt_succ_of_lt hk)))

theorem le_maxR (n : ℕ) (f : ℕ → ℕ) (k : ℕ) (hk : k < n) : f k ≤ maxR n f := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    rw [maxR_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
    · exact le_trans (ih h) (le_max_right _ _)
    · rw [h]
      exact le_max_left _ _

theorem nmod (x y : ℕ) : Nat.mod x y = x % y := rfl

theorem ndiv (x y : ℕ) : Nat.div x y = x / y := rfl

noncomputable def allI (a w : ℕ) (f : ℕ → Bool) : Bool := allR w fun t => f (Nat.add a t)

theorem allI_get (a w : ℕ) (f : ℕ → Bool) (h : allI a w f = true) (k : ℕ) (h1 : a ≤ k)
    (h2 : k < a + w) : f k = true := by
  have := (allR_iff _ _).1 h (k - a) (by omega)
  rwa [Nat.add_eq, Nat.add_sub_cancel' h1] at this

def AW (i : ℕ) : ℕ := tgetN 444691290230 4 i

def BW (i : ℕ) : ℕ := tgetN 742437307205 4 i

def CW (s i : ℕ) : ℕ := tgetN (CcT s) 4 i

theorem A_W (i : Fin 10) : Ac i = (AW i.val : ℤ) - 8 := by rw [Ac, tget, Int.subNatNat_eq_coe]; rfl

theorem B_W (i : Fin 10) : Bc i = (BW i.val : ℤ) - 8 := by rw [Bc, tget, Int.subNatNat_eq_coe]; rfl

theorem C_W (s : Fin 8) (i : Fin 10) : Cc s i = (CW s.val i.val : ℤ) - 8 := by rw [Cc, tget, Int.subNatNat_eq_coe]; rfl

def gcV (k : ℕ) : ℕ := ctabN 296002377 3 k

def gcN (k : ℕ) : ℤ := (gcV k : ℤ)

def gc (i : Fin 10) : ℤ := gcN i.val

def ApV (k : ℕ) : ℕ := ctabN 156120712 3 k

def ApN (k : ℕ) : ℤ := (ApV k : ℤ) - 2

def Ap (i : Fin 10) : ℤ := ApN i.val

def BpV (k : ℕ) : ℕ := ctabN 379441054465 4 k

def BpN (k : ℕ) : ℤ := (BpV k : ℤ) - 4

def Bp (i : Fin 10) : ℤ := BpN i.val

def alV (k : ℕ) : ℕ := ctabN 287122 2 k

def alN (k : ℕ) : ℤ := (alV k : ℤ) - 1

def al (i : Fin 10) : ℤ := alN i.val

def beV (k : ℕ) : ℕ := ctabN 628804 2 k

def beN (k : ℕ) : ℤ := (beV k : ℤ) - 1

def be (i : Fin 10) : ℤ := beN i.val

def primK : PLift (∀ i : Fin 10, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧ al i * Ap i + be i * Bp i = 1) :=
  ⟨by decide +kernel⟩

theorem prim : ∀ i : Fin 10, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧ al i * Ap i + be i * Bp i = 1 := primK.down

def Dm (i j : Fin 10) : ℤ := Ac j * Bp i - Bc j * Ap i

def ka (i j : Fin 10) : ℤ := Ac j * al i + Bc j * be i

def orientK : PLift (∀ i : Fin 10, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0) :=
  ⟨by decide +kernel⟩

theorem orient : ∀ i : Fin 10, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0 := orientK.down

def par (s : Fin 8) (i : Fin 10) (c u : ℤ) : V :=
  (al i * c + Bp i * u, be i * c - Ap i * u, s)

theorem pot_par (s : Fin 8) (i j : Fin 10) (c u : ℤ) :
    pot (par s i c u) j = ka i j * c + Dm i j * u + Cc s j := by
  simp only [pot, par, ka, Dm]
  ring

theorem par_inv (v : V) (i : Fin 10) :
    v = par v.2.2 i (Ap i * v.1 + Bp i * v.2.1) (be i * v.1 - al i * v.2.1) := by
  obtain ⟨x, y, s⟩ := v
  have hb := (prim i).2.2.2
  simp only [par, Prod.mk.injEq, and_true]
  constructor
  · linear_combination (-x) * hb
  · linear_combination (-y) * hb

theorem pot_lev (v : V) (i : Fin 10) : pot v i = gc i * (Ap i * v.1 + Bp i * v.2.1) + Cc v.2.2 i := by
  obtain ⟨h1, h2, -, -⟩ := prim i
  simp only [pot]
  rw [h1, h2]
  ring

theorem par_inj (s : Fin 8) (i : Fin 10) (c : ℤ) : Function.Injective (par s i c) := by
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

theorem F_attained (v : V) : ∃ k : Fin 10, pot v k = F v := by
  by_contra hne
  have h : ∀ k, pot v k ≤ F v - 1 := fun k => by
    have h1 := le_F v k
    have h2 : pot v k ≠ F v := fun e => hne ⟨k, e⟩
    omega
  have := F_le v (F v - 1) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9)
  omega

noncomputable def fi (v : V) : Fin 10 := Fin.find (fun k => pot v k = F v) (F_attained v)

theorem fi_spec (v : V) : pot v (fi v) = F v ∧ ∀ j, j < fi v → pot v j < F v :=
  ⟨Fin.find_spec (F_attained v), fun j hj =>
    lt_of_le_of_ne (le_F v j) (Fin.find_min (F_attained v) hj)⟩

theorem fi_iff (v : V) (i : Fin 10) : fi v = i ↔ pot v i = F v ∧ ∀ j, j < i → pot v j < F v := by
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

theorem piece_iff (v : V) (i : Fin 10) (n : ℤ) :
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

def prevF (i : ℕ) : ℕ := Nat.mod (Nat.add i 9) 10

def nextF (i : ℕ) : ℕ := Nat.mod (Nat.add i 1) 10

def ehV (k : ℕ) : ℕ := ctabN 1022 1 k

def ekV (k : ℕ) : ℕ := ctabN 512 1 k

def fin_prevK : PLift (∀ i : Fin 10, (i - 1).val = prevF i.val ∧ (if i - 1 < i then (1 : ℤ) else 0) = (ehV i.val : ℤ)) :=
  ⟨by decide +kernel⟩

theorem fin_prev : ∀ i : Fin 10, (i - 1).val = prevF i.val ∧ (if i - 1 < i then (1 : ℤ) else 0) = (ehV i.val : ℤ) := fin_prevK.down

def fin_nextK : PLift (∀ i : Fin 10, (i + 1).val = nextF i.val ∧ (if i + 1 < i then (1 : ℤ) else 0) = (ekV i.val : ℤ)) :=
  ⟨by decide +kernel⟩

theorem fin_next : ∀ i : Fin 10, (i + 1).val = nextF i.val ∧ (if i + 1 < i then (1 : ℤ) else 0) = (ekV i.val : ℤ) := fin_nextK.down

def cf1V (k : ℕ) : ℕ := ctabN 6527563942441382164991756706113957329333972084249825569745705006235491855796018659790803117890518275341990852637491200 4 k

def cf2V (k : ℕ) : ℕ := ctabN 638802079447310946556546900647338576427855351490304720186865613825217922515058326374642506396657102097120085363831296 4 k

def cf3V (k : ℕ) : ℕ := ctabN 21597818712158247505422136602708315156956621768102946858172546931511926804538577450736192 3 k

def cf0V (k : ℕ) : ℕ := ctabN 81430772724088651052447925266973189895140305306536399656317765003976735040723154412979390980242814460100771545423872 4 k

def cf1 (i j : Fin 10) : ℤ := (cf1V (j.val + 10 * i.val) : ℤ)

def cf2 (i j : Fin 10) : ℤ := (cf2V (j.val + 10 * i.val) : ℤ)

def cf3 (i j : Fin 10) : ℤ := (cf3V (j.val + 10 * i.val) : ℤ)

def cf0 (i j : Fin 10) : ℤ := (cf0V (j.val + 10 * i.val) : ℤ)

def certG (i j : Fin 10) : Prop :=
  let h := i - 1
  let k := i + 1
  0 ≤ cf1 i j ∧ 0 ≤ cf2 i j ∧ 0 ≤ cf3 i j ∧ 0 ≤ cf0 i j ∧
    cf1 i j * (Ac h - Ac i) + cf2 i j * (Ac k - Ac i) + cf3 i j * (Ac i - Ac j) - cf0 i j * Ac i = 0 ∧
    cf1 i j * (Bc h - Bc i) + cf2 i j * (Bc k - Bc i) + cf3 i j * (Bc i - Bc j) - cf0 i j * Bc i = 0

def certC (s : Fin 8) (i j : Fin 10) : Prop :=
  let h := i - 1
  let k := i + 1
  0 < cf1 i j * (Cc s h - Cc s i + (if h < i then 1 else 0)) +
    cf2 i j * (Cc s k - Cc s i + (if k < i then 1 else 0)) + cf3 i j * (Cc s i - Cc s j) +
    cf0 i j * (4 - Cc s i)

def nearB (i j : ℕ) : Bool := Nat.beq j i || Nat.beq j (nextF i) || Nat.beq j (prevF i)

def certGN (i j : ℕ) : Bool :=
  Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 10 i))) (AW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 10 i))) (AW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 10 i))) (AW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 10 i))) 8))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 10 i))) (cf2V (Nat.add j (Nat.mul 10 i)))) (cf0V (Nat.add j (Nat.mul 10 i)))) (AW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 10 i))) (AW j))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 10 i))) (BW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 10 i))) (BW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 10 i))) (BW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 10 i))) 8))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 10 i))) (cf2V (Nat.add j (Nat.mul 10 i)))) (cf0V (Nat.add j (Nat.mul 10 i)))) (BW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 10 i))) (BW j)))

def certCN (s i j : ℕ) : Bool :=
  Nat.blt (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 10 i))) (cf2V (Nat.add j (Nat.mul 10 i)))) (cf0V (Nat.add j (Nat.mul 10 i)))) (CW s i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 10 i))) (CW s j)))
    (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 10 i))) (Nat.add (CW s (prevF i)) (ehV i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 10 i))) (Nat.add (CW s (nextF i)) (ekV i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 10 i))) (CW s i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 10 i))) 12))

def certGK : PLift ((allR 10 fun i => allR 10 fun j => nearB i j || certGN i j) = true) :=
  ⟨by decide +kernel⟩

noncomputable def certS (s : ℕ) : Bool := allR 10 fun i => allR 10 fun j => nearB i j || certCN s i j

def certCK0 : PLift (allI 0 8 certS = true) :=
  ⟨by decide +kernel⟩

theorem cert_ok (s : ℕ) (hs : s < 8) : certS s = true := by
  exact allI_get _ _ _ certCK0.down s (by omega) (by omega)

theorem beq_ff (x y : ℕ) (h : x ≠ y) : Nat.beq x y = false := by
  cases hb : Nat.beq x y
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem near_false (i j : Fin 10) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
    nearB i.val j.val = false := by
  obtain ⟨a1, -⟩ := fin_prev i
  obtain ⟨b1, -⟩ := fin_next i
  have n1 : j.val ≠ i.val := fun h => e2 (Fin.ext h)
  have n2 : j.val ≠ nextF i.val := fun h => e3 (Fin.ext (h.trans b1.symm))
  have n3 : j.val ≠ prevF i.val := fun h => e1 (Fin.ext (h.trans a1.symm))
  rw [nearB, beq_ff _ _ n1, beq_ff _ _ n2, beq_ff _ _ n3]
  rfl

theorem certG_ok (i j : Fin 10) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) : certG i j := by
  obtain ⟨a1, -⟩ := fin_prev i
  obtain ⟨b1, -⟩ := fin_next i
  have hk := (allR_iff _ _).1 ((allR_iff _ _).1 certGK.down i.val i.isLt) j.val j.isLt
  rw [near_false i j e1 e2 e3, Bool.false_or] at hk
  simp only [certGN, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq] at hk
  obtain ⟨hA, hB⟩ := hk
  have cA := congrArg (Nat.cast : ℕ → ℤ) hA
  have cB := congrArg (Nat.cast : ℕ → ℤ) hB
  push_cast at cA cB
  simp only [certG, cf1, cf2, cf3, cf0, A_W, B_W, a1, b1]
  refine ⟨by positivity, by positivity, by positivity, by positivity, by linear_combination cA,
    by linear_combination cB⟩

theorem certC_ok (s : Fin 8) (i j : Fin 10) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
    certC s i j := by
  obtain ⟨a1, a2⟩ := fin_prev i
  obtain ⟨b1, b2⟩ := fin_next i
  have hk := (allR_iff _ _).1 ((allR_iff _ _).1 (cert_ok s.val s.isLt) i.val i.isLt) j.val j.isLt
  rw [near_false i j e1 e2 e3, Bool.false_or] at hk
  simp only [certCN, Nat.blt_eq, Nat.add_eq, Nat.mul_eq] at hk
  have ck := (Nat.cast_lt (α := ℤ)).mpr hk
  push_cast at ck
  simp only [certC, cf1, cf2, cf3, cf0, a2, b2, C_W, a1, b1]
  ring_nf at ck ⊢
  linarith

theorem farkas4 (v : V) (h i k j : Fin 10) (e1 e2 r l1 l2 l3 l0 : ℤ)
    (hl : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ l0)
    (hx : l1 * (Ac h - Ac i) + l2 * (Ac k - Ac i) + l3 * (Ac i - Ac j) - l0 * Ac i = 0)
    (hy : l1 * (Bc h - Bc i) + l2 * (Bc k - Bc i) + l3 * (Bc i - Bc j) - l0 * Bc i = 0)
    (hc : 0 < l1 * (Cc v.2.2 h - Cc v.2.2 i + e1) + l2 * (Cc v.2.2 k - Cc v.2.2 i + e2) +
      l3 * (Cc v.2.2 i - Cc v.2.2 j) + l0 * (r - Cc v.2.2 i))
    (f1 : pot v h ≤ pot v i - e1) (f2 : pot v k ≤ pot v i - e2) (f3 : pot v i ≤ pot v j)
    (f0 : r ≤ pot v i) : False := by
  have g1 := mul_nonpos_of_nonneg_of_nonpos hl.1 (show pot v h - pot v i + e1 ≤ 0 by linarith)
  have g2 := mul_nonpos_of_nonneg_of_nonpos hl.2.1 (show pot v k - pot v i + e2 ≤ 0 by linarith)
  have g3 := mul_nonpos_of_nonneg_of_nonpos hl.2.2.1 (show pot v i - pot v j ≤ 0 by linarith)
  have g0 := mul_nonpos_of_nonneg_of_nonpos hl.2.2.2 (show r - pot v i ≤ 0 by linarith)
  have e : l1 * (pot v h - pot v i + e1) + l2 * (pot v k - pot v i + e2) +
      l3 * (pot v i - pot v j) + l0 * (r - pot v i) =
      l1 * (Cc v.2.2 h - Cc v.2.2 i + e1) + l2 * (Cc v.2.2 k - Cc v.2.2 i + e2) +
        l3 * (Cc v.2.2 i - Cc v.2.2 j) + l0 * (r - Cc v.2.2 i) := by
    simp only [pot]
    linear_combination v.1 * hx + v.2.1 * hy
  linarith

def lev (s : Fin 8) (i : Fin 10) (n : ℤ) : ℤ := (n - Cc s i) / gc i

theorem lev_mul (s : Fin 8) (i : Fin 10) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    gc i * lev s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)

def Rb (s : Fin 8) (i j : Fin 10) (n : ℤ) : ℤ :=
  n - (if j < i then 1 else 0) - ka i j * lev s i n - Cc s j

def hi (s : Fin 8) (i : Fin 10) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)

def lo (s : Fin 8) (i : Fin 10) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))

theorem pot_le_iff (s : Fin 8) (i j : Fin 10) (n u : ℤ) :
    pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [pot_par, Rb]
  constructor <;> intro h <;> linarith

theorem le_hi_iff (s : Fin 8) (i : Fin 10) (n u : ℤ) :
    u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (orient i).1, mul_comm]

theorem lo_le_iff (s : Fin 8) (i : Fin 10) (n u : ℤ) :
    lo s i n ≤ u ↔ Dm i (i + 1) * u ≤ Rb s i (i + 1) n := by
  have hd : 0 < -Dm i (i + 1) := by linarith [(orient i).2]
  rw [lo, neg_le, Int.le_ediv_iff_mul_le hd]
  constructor <;> intro h <;> linarith

theorem ka_self (i : Fin 10) : ka i i = gc i := by
  obtain ⟨h1, h2, -, hb⟩ := prim i
  rw [ka, h1, h2]
  linear_combination (gc i) * hb

theorem Dm_self (i : Fin 10) : Dm i i = 0 := by
  obtain ⟨h1, h2, -, -⟩ := prim i
  rw [Dm, h1, h2]
  ring

theorem pot_par_self (s : Fin 8) (i : Fin 10) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    pot (par s i (lev s i n) u) i = n := by
  rw [pot_par, ka_self, Dm_self, lev_mul s i n hd]
  ring

theorem par_piece (s : Fin 8) (i : Fin 10) (n u : ℤ) (hn : 4 ≤ n)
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
  obtain ⟨c1, c2, c3, c0, cx, cy⟩ := certG_ok i j e1 e2 e3
  have cc := certC_ok s i j e1 e2 e3
  simp only [certC] at cc
  by_contra hne
  have f3 : pot (par s i (lev s i n) u) i ≤ pot (par s i (lev s i n) u) j := by
    have := (ite01 (j < i)).2
    rw [hi']
    linarith [not_le.1 hne]
  exact farkas4 (par s i (lev s i n) u) (i - 1) i (i + 1) j _ _ 4 _ _ _ _ ⟨c1, c2, c3, c0⟩ cx cy cc
    (by rw [hi']; exact hh) (by rw [hi']; exact hk) f3 (by rw [hi']; exact hn)

def cbK : PLift ((allR 8 fun s => allR 10 fun i => Nat.ble (CW s i) 11 && Nat.ble 8 (Nat.add (CW s i) 3)) = true) :=
  ⟨by decide +kernel⟩

theorem Cbound (s : Fin 8) (j : Fin 10) : -3 ≤ Cc s j ∧ Cc s j ≤ 3 := by
  have h := (allR_iff _ _).1 ((allR_iff _ _).1 cbK.down s.val s.isLt) j.val j.isLt
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  rw [C_W]
  omega

noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 3)) (1 * n + 3) ×ˢ
    (Finset.Icc (-(1 * n + 3)) (1 * n + 3) ×ˢ Finset.univ)

def box_pairsK : PLift (3 * Ac 4 + 2 * Ac 5 = 10 ∧ 3 * Bc 4 + 2 * Bc 5 = 0 ∧
    2 * Ac 0 + 3 * Ac 9 = (-10) ∧ 2 * Bc 0 + 3 * Bc 9 = 0 ∧
    1 * Ac 7 + 0 * Ac 7 = 0 ∧ 1 * Bc 7 + 0 * Bc 7 = 5 ∧
    1 * Ac 2 + 0 * Ac 2 = 0 ∧ 1 * Bc 2 + 0 * Bc 2 = (-5)) :=
  ⟨by decide +kernel⟩

theorem box_pairs : 3 * Ac 4 + 2 * Ac 5 = 10 ∧ 3 * Bc 4 + 2 * Bc 5 = 0 ∧
    2 * Ac 0 + 3 * Ac 9 = (-10) ∧ 2 * Bc 0 + 3 * Bc 9 = 0 ∧
    1 * Ac 7 + 0 * Ac 7 = 0 ∧ 1 * Bc 7 + 0 * Bc 7 = 5 ∧
    1 * Ac 2 + 0 * Ac 2 = 0 ∧ 1 * Bc 2 + 0 * Bc 2 = (-5) := box_pairsK.down

theorem coord_le (x y : ℤ) (s : Fin 8) :
    10 * x ≤ 5 * F (x, y, s) + 15 ∧
    10 * (-x) ≤ 5 * F (x, y, s) + 15 ∧
    5 * y ≤ 1 * F (x, y, s) + 3 ∧
    5 * (-y) ≤ 1 * F (x, y, s) + 3 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := box_pairs
  have e0 : 3 * pot (x, y, s) 4 + 2 * pot (x, y, s) 5 =
      10 * x + 3 * Cc s 4 + 2 * Cc s 5 := by
    simp only [pot]; linear_combination x * p1 + y * p2
  have q0 := le_F (x, y, s) 4
  have r0 := le_F (x, y, s) 5
  have k0 := Cbound s 4
  have l0 := Cbound s 5
  have e1 : 2 * pot (x, y, s) 0 + 3 * pot (x, y, s) 9 =
      10 * (-x) + 2 * Cc s 0 + 3 * Cc s 9 := by
    simp only [pot]; linear_combination x * p3 + y * p4
  have q1 := le_F (x, y, s) 0
  have r1 := le_F (x, y, s) 9
  have k1 := Cbound s 0
  have l1 := Cbound s 9
  have e2 : 1 * pot (x, y, s) 7 + 0 * pot (x, y, s) 7 =
      5 * y + 1 * Cc s 7 + 0 * Cc s 7 := by
    simp only [pot]; linear_combination x * p5 + y * p6
  have q2 := le_F (x, y, s) 7
  have r2 := le_F (x, y, s) 7
  have k2 := Cbound s 7
  have l2 := Cbound s 7
  have e3 : 1 * pot (x, y, s) 2 + 0 * pot (x, y, s) 2 =
      5 * (-y) + 1 * Cc s 2 + 0 * Cc s 2 := by
    simp only [pot]; linear_combination x * p7 + y * p8
  have q3 := le_F (x, y, s) 2
  have r3 := le_F (x, y, s) 2
  have k3 := Cbound s 2
  have l3 := Cbound s 2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem mem_Bx (v : V) (n : ℤ) (h : F v ≤ n) : v ∈ Bx n := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  have h0 := F_nonneg (x, y, s)
  simp only [Bx, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  omega

noncomputable def PF (s : Fin 8) (i : Fin 10) (n : ℤ) : Finset V :=
  (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)

theorem piece_eq (s : Fin 8) (i : Fin 10) (n : ℤ) (hn : 4 ≤ n) :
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

def inner (s : Fin 8) (i : Fin 10) (n : ℤ) : ℤ :=
  if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0

theorem card_piece (s : Fin 8) (i : Fin 10) (n : ℤ) (hn : 4 ≤ n) :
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

theorem cnt_eq_sum (n : ℤ) : cnt n = ∑ p : Fin 8 × Fin 10, (PF p.1 p.2 n).card := by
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

def S (n : ℤ) : ℤ := ∑ p : Fin 8 × Fin 10, inner p.1 p.2 n

def LqV (k : ℕ) : ℕ := ctabN 560990324202462 5 k

def LqN (k : ℕ) : ℤ := (LqV k : ℤ)

def Lq (i : Fin 10) : ℤ := LqN i.val

def mhV (k : ℕ) : ℕ := ctabN 18147076227225 5 k

def mhN (k : ℕ) : ℤ := (mhV k : ℤ) - 10

def mh (i : Fin 10) : ℤ := mhN i.val

def mkV (k : ℕ) : ℕ := ctabN 958312458996288 5 k

def mkN (k : ℕ) : ℤ := (mkV k : ℤ) - 12

def mk (i : Fin 10) : ℤ := mkN i.val

def shift_okK : PLift (∀ i : Fin 10, (30 : ℤ) = gc i * Lq i ∧ 30 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 30 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i) :=
  ⟨by decide +kernel⟩

theorem shift_ok : ∀ i : Fin 10, (30 : ℤ) = gc i * Lq i ∧ 30 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 30 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := shift_okK.down

theorem inner_shift (s : Fin 8) (i : Fin 10) (n : ℤ) :
    inner s i (n + 30) = inner s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := shift_ok i
  have hg := (prim i).2.2.1
  have hx : n + 30 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 30 - Cc s i) % gc i = (n - Cc s i) % gc i := by
    rw [hx, Int.add_mul_emod_self_left]
  have hl : lev s i (n + 30) = lev s i n + Lq i := by
    rw [lev, lev, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 30) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by
    rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 30) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by
    rw [← e2]; simp only [Rb, hl]; ring
  rw [inner, inner, hm]
  split_ifs
  · simp only [hi, lo, r1, r2]
    rw [Int.add_mul_ediv_left _ _ (ne_of_gt (orient i).1),
      Int.add_mul_ediv_left _ _ (ne_of_gt (show 0 < -Dm i (i + 1) by linarith [(orient i).2]))]
    ring
  · ring

def Gs (n : ℤ) : ℤ :=
  ∑ q : Fin 8 × Fin 10, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)

theorem S_shift (n : ℤ) : S (n + 30) = S n + Gs n := by
  simp only [S, Gs, inner_shift, Finset.sum_add_distrib]

theorem Gs_periodic (x q : ℤ) : Gs (x + 30 * q) = Gs x := by
  simp only [Gs]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : x + 30 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (Lq r.2 * q) := by
    linear_combination q * (shift_ok r.2).1
  rw [e, Int.add_mul_emod_self_left]

def uhPV (k : ℕ) : ℕ := ctabN 19038789 3 k

def uhMV (k : ℕ) : ℕ := ctabN 528900 2 k

def ukPV (k : ℕ) : ℕ := ctabN 673468488 3 k

def ukMV (k : ℕ) : ℕ := ctabN 67650 2 k

def dhV (k : ℕ) : ℕ := ctabN 227996291418 4 k

def dkV (k : ℕ) : ℕ := ctabN 775347309 3 k

def mhkV (k : ℕ) : ℕ := ctabN 351117057027 4 k

def uh (i : Fin 10) : ℤ := (uhPV i.val : ℤ) - uhMV i.val

def uk (i : Fin 10) : ℤ := (ukPV i.val : ℤ) - ukMV i.val

def dh (i : Fin 10) : ℤ := dhV i.val

def dk (i : Fin 10) : ℤ := dkV i.val

def tab_facetK : PLift (∀ i : Fin 10, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i) :=
  ⟨by decide +kernel⟩

theorem tab_facet : ∀ i : Fin 10, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i := tab_facetK.down

def PP (s i : ℕ) : ℕ := ctabN 6901851871204429568805426926828737931214134764432029898394118939218112 3 (Nat.add i (Nat.mul 10 s))

def QQ (s i : ℕ) : ℕ := ctabN 277173691496846398816314783481468672793243422872120726800618884240451602 3 (Nat.add i (Nat.mul 10 s))

def AH (s i : ℕ) : ℕ := ctabN 2533200181652195612480183049777335672313933931482693788430352275118677920742481436395492247496463567836384949159657547 5 (Nat.add i (Nat.mul 10 s))

def AK (s i : ℕ) : ℕ := ctabN 834436776838050273501269278402161796177054456855001633279719682620273522547449665059850457657649 4 (Nat.add i (Nat.mul 10 s))

def WH (s i : ℕ) : ℕ := ctabN 1469242372740330617888299725941085436054405527506833345719057397207058549889427621189448576533104 4 (Nat.add i (Nat.mul 10 s))

def WK (s i : ℕ) : ℕ := ctabN 50090762428338629982292279405822629132408680952726851333782221750701554471143255570825111166989 4 (Nat.add i (Nat.mul 10 s))

noncomputable def pieceOK : Bool :=
  allR 8 fun s => allR 10 fun i =>
    Nat.blt (PP s i) (gcV i) &&
    Nat.beq 12 (Nat.add (Nat.add (Nat.mul (gcV i) (QQ s i)) (PP s i)) (CW s i)) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AH s i) (Nat.mul (uhMV i) (QQ s i))) (CW s (prevF i))) (ehV i)) (Nat.mul (uhMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (uhPV i) (QQ s i)) (CW s i)) (Nat.mul (dhV i) (WH s i))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AK s i) (Nat.mul (ukMV i) (QQ s i))) (CW s (nextF i))) (ekV i)) (Nat.mul (ukMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (ukPV i) (QQ s i)) (CW s i)) (Nat.mul (dkV i) (WK s i)))

def pieceOK_eqK : PLift (pieceOK = true) :=
  ⟨by decide +kernel⟩

theorem pieceOK_eq : pieceOK = true := pieceOK_eqK.down

theorem piece_facts (s : Fin 8) (i : Fin 10) :
    PP s.val i.val < gcV i.val ∧
    (4 : ℤ) - Cc s i = gc i * ((QQ s.val i.val : ℤ) - 0) + PP s.val i.val ∧
    (AH s.val i.val : ℤ) = uh i * ((QQ s.val i.val : ℤ) - 0) +
      (Cc s i - Cc s (i - 1) - (if i - 1 < i then 1 else 0)) + dh i * WH s.val i.val -
      (uhMV i.val : ℤ) * LqV i.val ∧
    (AK s.val i.val : ℤ) = uk i * ((QQ s.val i.val : ℤ) - 0) +
      (Cc s i - Cc s (i + 1) - (if i + 1 < i then 1 else 0)) + dk i * WK s.val i.val -
      (ukMV i.val : ℤ) * LqV i.val := by
  have h := (allR_iff _ _).1 ((allR_iff _ _).1 pieceOK_eq s.val s.isLt) i.val i.isLt
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.add_eq, Nat.mul_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨a1, a2⟩ := fin_prev i
  obtain ⟨b1, b2⟩ := fin_next i
  have c2 := congrArg (Nat.cast : ℕ → ℤ) h2
  have c3 := congrArg (Nat.cast : ℕ → ℤ) h3
  have c4 := congrArg (Nat.cast : ℕ → ℤ) h4
  push_cast at c2 c3 c4
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [C_W, show gc i = ((gcV i.val : ℕ) : ℤ) from rfl]
    linear_combination c2
  · rw [a2, C_W, C_W, a1, show uh i = (uhPV i.val : ℤ) - uhMV i.val from rfl,
      show dh i = ((dhV i.val : ℕ) : ℤ) from rfl]
    linear_combination c3
  · rw [b2, C_W, C_W, b1, show uk i = (ukPV i.val : ℤ) - ukMV i.val from rfl,
      show dk i = ((dkV i.val : ℕ) : ℤ) from rfl]
    linear_combination c4

def tauN (s i r : ℕ) : ℕ := Nat.div (Nat.add (PP s i) r) (gcV i)

def divN (s i r : ℕ) : Bool := Nat.beq (Nat.mod (Nat.add (PP s i) r) (gcV i)) 0

def numH (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AH s i) (Nat.mul (uhPV i) (tauN s i r))) (Nat.mul (uhMV i) (Nat.sub (LqV i) (tauN s i r)))

def numK (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AK s i) (Nat.mul (ukPV i) (tauN s i r))) (Nat.mul (ukMV i) (Nat.sub (LqV i) (tauN s i r)))

def lenN (s i r : ℕ) : ℕ := Nat.add (Nat.add (Nat.div (numH s i r) (dhV i)) (Nat.div (numK s i r) (dkV i))) 1

def wN (s i : ℕ) : ℕ := Nat.add (WH s i) (WK s i)

def innerZ (s i r : ℕ) : ℤ := if divN s i r = true then (lenN s i r : ℤ) - (wN s i : ℤ) else 0

theorem ediv_shift (X : ℤ) (N W d : ℕ) (hd : 0 < d) (h : X + d * W = N) :
    X / d = ((N / d : ℕ) : ℤ) - W := by
  rw [Int.natCast_ediv, show X = (N : ℤ) + (-(W : ℤ)) * d by linear_combination h,
    Int.add_mul_ediv_right _ _ (by exact_mod_cast hd.ne')]
  ring

theorem div_nat (s : Fin 8) (i : Fin 10) (r : ℕ) :
    ((4 : ℤ) + r - Cc s i) % gc i = 0 ↔ divN s.val i.val r = true := by
  obtain ⟨-, hQ, -, -⟩ := piece_facts s i
  rw [show (4 : ℤ) + r - Cc s i = ((PP s.val i.val + r : ℕ) : ℤ) + gc i * ((QQ s.val i.val : ℤ) - 0) by
    push_cast; linear_combination hQ, Int.add_mul_emod_self_left]
  simp only [divN, Nat.beq_eq, Nat.add_eq, nmod]
  rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl, ← Int.natCast_emod, Nat.cast_eq_zero]

theorem inner_nat (s : Fin 8) (i : Fin 10) (r : ℕ) (hr : r < 30) :
    inner s i ((4 : ℤ) + r) = innerZ s.val i.val r := by
  obtain ⟨hP, hQ, hAh, hAk⟩ := piece_facts s i
  obtain ⟨f1, f2, f3, f4, -⟩ := tab_facet i
  obtain ⟨o1, o2⟩ := orient i
  have hL : (30 : ℤ) = gc i * Lq i := (shift_ok i).1
  rw [inner, innerZ]
  by_cases hd : divN s.val i.val r = true
  · rw [if_pos ((div_nat s i r).2 hd), if_pos hd]
    have hg0 : 0 < gcV i.val := by
      have := (prim i).2.2.1
      rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl] at this
      exact_mod_cast this
    have hd' : (PP s.val i.val + r) % gcV i.val = 0 := by
      simpa only [divN, Nat.beq_eq, Nat.add_eq, nmod] using hd
    have hτ : tauN s.val i.val r ≤ LqV i.val := by
      have h2 : 30 = gcV i.val * LqV i.val := by
        rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl, show Lq i = ((LqV i.val : ℕ) : ℤ) from rfl] at hL
        exact_mod_cast hL
      simp only [tauN, Nat.add_eq, ndiv]
      apply Nat.lt_succ_iff.1
      rw [Nat.div_lt_iff_lt_mul hg0, Nat.succ_eq_add_one]
      nlinarith
    have hτg : ((PP s.val i.val : ℕ) : ℤ) + r = gc i * (tauN s.val i.val r : ℤ) := by
      have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd')
      simp only [tauN, Nat.add_eq, ndiv]
      rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl]
      exact_mod_cast this.symm
    have hl : lev s i ((4 : ℤ) + r) = ((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r := by
      rw [lev, show (4 : ℤ) + r - Cc s i = gc i * (((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r) by
        linear_combination hQ + hτg, Int.mul_ediv_cancel_left _ (ne_of_gt (prim i).2.2.1)]
    have hka : ka i (i - 1) = gc i - uh i := by linarith
    have hkb : ka i (i + 1) = gc i - uk i := by linarith
    have kh : Rb s i (i - 1) ((4 : ℤ) + r) + (dhV i.val : ℤ) * (WH s.val i.val : ℤ) =
        (numH s.val i.val r : ℤ) := by
      simp only [numH, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast [Nat.cast_sub hτ]
      rw [Rb, hl, hka]
      simp only [uh, dh] at hAh ⊢
      linear_combination hQ + hτg - hAh
    have kk : Rb s i (i + 1) ((4 : ℤ) + r) + (dkV i.val : ℤ) * (WK s.val i.val : ℤ) =
        (numK s.val i.val r : ℤ) := by
      simp only [numK, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast [Nat.cast_sub hτ]
      rw [Rb, hl, hkb]
      simp only [uk, dk] at hAk ⊢
      linear_combination hQ + hτg - hAk
    have dh0 : 0 < dhV i.val := by
      have : (0 : ℤ) < dhV i.val := by rw [show ((dhV i.val : ℕ) : ℤ) = dh i from rfl, f2]; exact o1
      exact_mod_cast this
    have dk0 : 0 < dkV i.val := by
      have : (0 : ℤ) < dkV i.val := by rw [show ((dkV i.val : ℕ) : ℤ) = dk i from rfl, f4]; linarith
      exact_mod_cast this
    rw [hi, lo, ← f2, ← f4, show dh i = ((dhV i.val : ℕ) : ℤ) from rfl,
      show dk i = ((dkV i.val : ℕ) : ℤ) from rfl, ediv_shift _ _ _ _ dh0 kh, ediv_shift _ _ _ _ dk0 kk]
    simp only [lenN, wN, Nat.add_eq, ndiv]
    push_cast
    ring
  · rw [if_neg (fun h => hd ((div_nat s i r).1 h)), if_neg hd]

def dtabV (k : ℕ) : ℕ := ctabN 956283900056563884077566145718984722063961146409404871135824466670953102 8 k

def tblV (k : ℕ) : ℕ := ctabN 997640243476614733356484387967215514005600959655248767172874185498300424 8 k

def initV (k : ℕ) : ℕ := ctabN 33 3 k

def dv (t : ℕ) : ℕ := dtabV (t % 30)

def b (n : ℕ) : ℕ :=
  if n < 2 then initV n else dv (n - 2) * ((n - 2) / 30) + tblV ((n - 2) % 30)

theorem b_step (n : ℕ) (hn : 2 ≤ n) : b (n + 30) = b n + dv (n - 2) := by
  rw [b, b, if_neg (show ¬ (n + 30 < 2) by omega), if_neg (show ¬ (n < 2) by omega),
    show n + 30 - 2 = n - 2 + 30 by omega, dv, dv, Nat.add_mod_right,
    Nat.add_div_right _ (by norm_num : 0 < 30)]
  ring

theorem b_shift (n : ℕ) (hn : 2 ≤ n) : b (n + 30) = b n + 1 * dv (n - 2) := by
  rw [b, b, if_neg (show ¬ (n + 30 < 2) by omega), if_neg (show ¬ (n < 2) by omega),
    show n + 30 - 2 = n - 2 + 30 * 1 by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 30)]
  ring

theorem b_res (k j : ℕ) (hj : j < 30) : b (30 * k + (2 + j)) = dv j * k + tblV j := by
  rw [b, if_neg (show ¬ (30 * k + (2 + j) < 2) by omega),
    show 30 * k + (2 + j) - 2 = j + 30 * k by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 30), Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
  ring

noncomputable def periodR (r : ℕ) : Bool :=
  (allR 8 fun s => allR 10 fun i => !divN s i r || Nat.ble (wN s i) (lenN s i r)) &&
    Nat.beq (sumR 8 fun s => sumR 10 fun i => cond (divN s i r) (Nat.sub (lenN s i r) (wN s i)) 0)
      (b (Nat.add 4 r)) &&
    Nat.beq (sumR 8 fun s => sumR 10 fun i => cond (divN s i r) (mhkV i) 0)
      (Nat.mul 1 (dv (Nat.add 2 r)))

def periodK0 : PLift (allI 0 18 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK1 : PLift (allI 18 12 periodR = true) :=
  ⟨by decide +kernel⟩

theorem period_facts (r : ℕ) (hr : r < 30) :
    (∀ s, s < 8 → ∀ i, i < 10 → divN s i r = true → wN s i ≤ lenN s i r) ∧
    (sumR 8 fun s => sumR 10 fun i => cond (divN s i r) (lenN s i r - wN s i) 0) = b (4 + r) ∧
    (sumR 8 fun s => sumR 10 fun i => cond (divN s i r) (mhkV i) 0) = 1 * dv (2 + r) := by
  have h : periodR r = true := by
    rcases (show r < 18 ∨ 18 ≤ r by omega) with h | h
    · exact allI_get _ _ _ periodK0.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK1.down r (by omega) (by omega)
  simp only [periodR, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun s hs i hi hd => ?_, h2, h3⟩
  have h4 := (allR_iff _ _).1 ((allR_iff _ _).1 h1 s hs) i hi
  rw [hd] at h4
  simpa using h4

theorem innerZ_eq (s i r : ℕ) (hs : s < 8) (hi : i < 10) (hr : r < 30) :
    innerZ s i r = ((cond (divN s i r) (lenN s i r - wN s i) 0 : ℕ) : ℤ) := by
  rw [innerZ]
  cases hd : divN s i r
  · simp
  · rw [if_pos rfl, cond_true, Nat.cast_sub ((period_facts r hr).1 s hs i hi hd)]

theorem sumR2 (f : ℕ → ℕ → ℕ) :
    ((sumR 8 fun s => sumR 10 fun i => f s i : ℕ) : ℤ) = ∑ q : Fin 8 × Fin 10, (f q.1.val q.2.val : ℤ) := by
  rw [Fintype.sum_prod_type, sumR_eq, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun s => ((sumR 10 fun i => f s i : ℕ) : ℤ)) 8]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [sumR_eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i => (f s.val i : ℤ)) 10]

theorem S_window (r : ℕ) (hr : r < 30) : S ((4 : ℤ) + r) = b (4 + r) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (period_facts r hr).2.1
  rw [sumR2] at h
  rw [← h, S]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [inner_nat q.1 q.2 r hr, innerZ_eq _ _ _ q.1.isLt q.2.isLt hr]

theorem Gs_window (r : ℕ) (hr : r < 30) : Gs ((4 : ℤ) + r) = ((1 * dv (2 + r) : ℕ) : ℤ) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (period_facts r hr).2.2
  rw [sumR2] at h
  rw [← h, Gs]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rcases Bool.eq_false_or_eq_true (divN q.1.val q.2.val r) with hd | hd
  · rw [if_pos ((div_nat q.1 q.2 r).2 hd), hd, cond_true, (tab_facet q.2).2.2.2.2]
  · rw [if_neg (fun h' => by
      have := (div_nat q.1 q.2 r).1 h'
      rw [hd] at this
      exact Bool.noConfusion this), hd]
    rfl

theorem inner_nonneg (s : Fin 8) (i : Fin 10) (n : ℤ) (hn : 4 ≤ n) : 0 ≤ inner s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 4 + t := ⟨(n - 4).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 30
    · rw [inner_nat s i t ht, innerZ_eq _ _ _ s.isLt i.isLt ht]
      exact Nat.cast_nonneg _
    · have := ih (t - 30) (by omega) (by omega)
      have e : (4 : ℤ) + t = (4 + (t - 30 : ℕ)) + 30 := by
        push_cast [Nat.cast_sub (by omega : 30 ≤ t)]; ring
      rw [e, inner_shift]
      have hpos : 0 ≤ mh i + mk i := by
        rw [← (tab_facet i).2.2.2.2]
        exact Nat.cast_nonneg _
      split_ifs <;> linarith

theorem cnt_eq_S (n : ℤ) (hn : 4 ≤ n) : (cnt n : ℤ) = S n := by
  rw [cnt_eq_sum, S, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [card_piece p.1 p.2 n hn]
  exact Int.toNat_of_nonneg (inner_nonneg p.1 p.2 n hn)

theorem grow (n : ℕ) (hn : 4 ≤ n) : (1 : ℤ) * (dv (n - 2) : ℤ) = Gs n := by
  have hr : (n - 4) % 30 < 30 := Nat.mod_lt _ (by norm_num)
  have e1 : (n : ℤ) = ((4 : ℤ) + (((n - 4) % 30 : ℕ) : ℤ)) + 30 * (((n - 4) / 30 : ℕ) : ℤ) := by
    omega
  have e2 : dv (n - 2) = dv (2 + (n - 4) % 30) := by
    simp only [dv]
    congr 1
    omega
  rw [e1, Gs_periodic, Gs_window _ hr, e2]
  push_cast
  ring

theorem S_eq_b (n : ℕ) (hn : 4 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 34
    · obtain ⟨r, rfl⟩ : ∃ r, n = 4 + r := ⟨n - 4, by omega⟩
      push_cast
      exact S_window r (by omega)
    · have h1 := ih (n - 30) (by omega) (by omega)
      have h2 := S_shift ((n - 30 : ℕ) : ℤ)
      have h3 := b_shift (n - 30) (by omega)
      have h4 := grow (n - 30) (by omega)
      rw [show n - 30 + 30 = n by omega] at h3
      rw [show ((n - 30 : ℕ) : ℤ) + 30 = n by omega] at h2
      rw [h2, h1, h3]
      push_cast
      linarith

theorem small_box (x y : ℤ) (s : Fin 8) (h : F (x, y, s) ≤ 3) :
    -3 ≤ x ∧ x ≤ 3 ∧ -1 ≤ y ∧ y ≤ 1 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  omega

def PtN (i a b s : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) a) 32) (Nat.mul (BW i) b)) (CW s i)

def NtN (i a b : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) 3) (BW i)) 8) (Nat.add (Nat.mul 8 a) (Nat.mul 8 b))

theorem pot_box (a b : ℕ) (s : Fin 8) (i : Fin 10) :
    pot ((a : ℤ) - 3, (b : ℤ) - 1, s) i = (PtN i.val a b s.val : ℤ) - NtN i.val a b := by
  simp only [pot, PtN, NtN, A_W, B_W, C_W, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

noncomputable def FN (a b s : ℕ) : ℕ := maxR 10 fun i => Nat.sub (PtN i a b s) (NtN i a b)

theorem F_FN (a b : ℕ) (s : Fin 8) : F ((a : ℤ) - 3, (b : ℤ) - 1, s) = (FN a b s.val : ℤ) := by
  have h0 := F_nonneg ((a : ℤ) - 3, (b : ℤ) - 1, s)
  simp only [FN, Nat.sub_eq]
  apply le_antisymm
  · obtain ⟨k, hk⟩ := F_attained ((a : ℤ) - 3, (b : ℤ) - 1, s)
    have h1 := pot_box a b s k
    have h2 := le_maxR 10 (fun i => PtN i a b s.val - NtN i a b) k.val k.isLt
    omega
  · have h3 : (maxR 10 fun i => PtN i a b s.val - NtN i a b) ≤
        (F ((a : ℤ) - 3, (b : ℤ) - 1, s)).toNat := by
      apply maxR_le
      intro k hk
      have h1 : pot ((a : ℤ) - 3, (b : ℤ) - 1, s) ⟨k, hk⟩ = (PtN k a b s.val : ℤ) - NtN k a b :=
        pot_box a b s ⟨k, hk⟩
      have h2 := le_F ((a : ℤ) - 3, (b : ℤ) - 1, s) ⟨k, hk⟩
      omega
    omega

noncomputable def cntB (f : ℕ) : ℕ :=
  sumR 7 fun a => sumR 3 fun b => sumR 8 fun s => cond (Nat.beq (FN a b s) f) 1 0

noncomputable def smallR (f : ℕ) : Bool := Nat.beq (cntB f) (b f)

def smallK0 : PLift (allI 2 2 smallR = true) :=
  ⟨by decide +kernel⟩

theorem small_eq (n : ℕ) (h1 : 2 ≤ n) (h2 : n < 4) : cntB n = b n := by
  have h : smallR n = true := by
    exact allI_get _ _ _ smallK0.down n (by omega) (by omega)
  simpa only [smallR, Nat.beq_eq] using h

def ib (q : ℕ × ℕ × Fin 8) : V := ((q.1 : ℤ) - 3, (q.2.1 : ℤ) - 1, q.2.2)

theorem ib_inj : Function.Injective ib := by
  rintro ⟨a, b, s⟩ ⟨a', b', s'⟩ h
  simp only [ib, Prod.mk.injEq] at h
  obtain ⟨h1, h2, rfl⟩ := h
  have e1 : a = a' := by omega
  have e2 : b = b' := by omega
  rw [e1, e2]

theorem cnt_small (f : ℕ) (hf : f ≤ 3) : cnt f = cntB f := by
  have hs : {v : V | F v = (f : ℤ)} = ↑(((Finset.range 7 ×ˢ (Finset.range 3 ×ˢ Finset.univ)).filter
      (fun q : ℕ × ℕ × Fin 8 => FN q.1 q.2.1 q.2.2.val = f)).image ib) := by
    ext ⟨x, y, s⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Set.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, and_true, Prod.exists]
    constructor
    · intro h
      obtain ⟨hx1, hx2, hy1, hy2⟩ := small_box x y s (by omega)
      refine ⟨(x + 3).toNat, (y + 1).toNat, s, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · have e := F_FN (x + 3).toNat (y + 1).toNat s
        rw [show (((x + 3).toNat : ℕ) : ℤ) - 3 = x by omega,
          show (((y + 1).toNat : ℕ) : ℤ) - 1 = y by omega, h] at e
        exact_mod_cast e.symm
      · simp only [ib, Prod.mk.injEq]
        exact ⟨by omega, by omega, by trivial⟩
    · rintro ⟨a, b, s', ⟨-, hF⟩, he⟩
      rw [← he, ib, F_FN, hF]
  rw [cnt, hs, Set.ncard_coe_finset, Finset.card_image_of_injective _ ib_inj, Finset.card_filter,
    Finset.sum_product, cntB, sumR_eq]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_product, sumR_eq]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [sumR_eq, ← Fin.sum_univ_eq_sum_range (fun s => cond (Nat.beq (FN a b s) f) 1 0) 8]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  dsimp only
  cases h : Nat.beq (FN a b s.val) f
  · rw [if_neg (Nat.ne_of_beq_eq_false h)]
    rfl
  · rw [if_pos (Nat.eq_of_beq_eq_true h)]
    rfl

theorem a_eq_cnt (n : ℕ) (hn : 2 ≤ n) : a n = cnt n := by
  rw [a_eq_F n hn, cnt]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  have := F_nonneg v
  omega

theorem a_eq_S (n : ℕ) (hn : 4 ≤ n) : (a n : ℤ) = S n := by
  rw [a_eq_cnt n (by omega)]
  exact cnt_eq_S n (by exact_mod_cast hn)

def smallR0K : PLift ((List.range 2).map b = [1, 4]) :=
  ⟨by decide +kernel⟩

theorem a_lt_R0 (n : ℕ) (hn : n < 2) : a n = b n := by
  have h : (List.range 2).map a = (List.range 2).map b := by
    rw [small_vals]
    exact smallR0K.down.symm
  exact List.map_inj_left.1 h n (List.mem_range.2 hn)

theorem a_eq_b (n : ℕ) : a n = b n := by
  rcases (show n < 2 ∨ (2 ≤ n ∧ n < 4) ∨ 4 ≤ n by omega) with h | ⟨h1, h2⟩ | h
  · exact a_lt_R0 n h
  · rw [a_eq_cnt n h1, cnt_small _ (by omega)]
    exact small_eq n h1 h2
  · have h1 := a_eq_S n h
    rw [S_eq_b n h] at h1
    exact_mod_cast h1
def drec_baseK : PLift (∀ t : ℕ, t < 30 → dv (t + 16) + 2 * dv (t + 15) + 2 * dv (t + 14) + 2 * dv (t + 13) + 2 * dv (t + 12) + 2 * dv (t + 4) + 2 * dv (t + 3) + 2 * dv (t + 2) + 2 * dv (t + 1) + dv (t + 0) = 3 * dv (t + 10) + 4 * dv (t + 9) + 4 * dv (t + 8) + 4 * dv (t + 7) + 3 * dv (t + 6)) :=
  ⟨by decide +kernel⟩

theorem drec_base : ∀ t : ℕ, t < 30 → dv (t + 16) + 2 * dv (t + 15) + 2 * dv (t + 14) + 2 * dv (t + 13) + 2 * dv (t + 12) + 2 * dv (t + 4) + 2 * dv (t + 3) + 2 * dv (t + 2) + 2 * dv (t + 1) + dv (t + 0) = 3 * dv (t + 10) + 4 * dv (t + 9) + 4 * dv (t + 8) + 4 * dv (t + 7) + 3 * dv (t + 6) := drec_baseK.down

theorem drec (t : ℕ) : (dv (t + 16) : ℤ) = -2 * (dv (t + 15) : ℤ) - 2 * (dv (t + 14) : ℤ) - 2 * (dv (t + 13) : ℤ) - 2 * (dv (t + 12) : ℤ) + 3 * (dv (t + 10) : ℤ) + 4 * (dv (t + 9) : ℤ) + 4 * (dv (t + 8) : ℤ) + 4 * (dv (t + 7) : ℤ) + 3 * (dv (t + 6) : ℤ) - 2 * (dv (t + 4) : ℤ) - 2 * (dv (t + 3) : ℤ) - 2 * (dv (t + 2) : ℤ) - 2 * (dv (t + 1) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 30 + o) := fun o => by
    rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 1, e 2, e 3, e 4, e 6, e 7, e 8, e 9, e 10, e 12, e 13, e 14, e 15, e 16]
  have h := congrArg (Nat.cast : ℕ → ℤ) (drec_base (t % 30) (Nat.mod_lt _ (by norm_num)))
  push_cast at h
  linarith

def recur_baseK : PLift (∀ q : ℕ, q < 30 → b (q + 18) + 2 * b (q + 17) + 2 * b (q + 16) + 2 * b (q + 15) + 2 * b (q + 14) + 2 * b (q + 6) + 2 * b (q + 5) + 2 * b (q + 4) + 2 * b (q + 3) + b (q + 2) = 3 * b (q + 12) + 4 * b (q + 11) + 4 * b (q + 10) + 4 * b (q + 9) + 3 * b (q + 8)) :=
  ⟨by decide +kernel⟩

theorem recur_base : ∀ q : ℕ, q < 30 → b (q + 18) + 2 * b (q + 17) + 2 * b (q + 16) + 2 * b (q + 15) + 2 * b (q + 14) + 2 * b (q + 6) + 2 * b (q + 5) + 2 * b (q + 4) + 2 * b (q + 3) + b (q + 2) = 3 * b (q + 12) + 4 * b (q + 11) + 4 * b (q + 10) + 4 * b (q + 9) + 3 * b (q + 8) := recur_baseK.down

theorem b_recur (q : ℕ) : (b (q + 18) : ℤ) = -2 * b (q + 17) - 2 * b (q + 16) - 2 * b (q + 15) - 2 * b (q + 14) + 3 * b (q + 12) + 4 * b (q + 11) + 4 * b (q + 10) + 4 * b (q + 9) + 3 * b (q + 8) - 2 * b (q + 6) - 2 * b (q + 5) - 2 * b (q + 4) - 2 * b (q + 3) - b (q + 2) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 30 ∨ 30 ≤ q by omega) with hq | hq
    · have h := congrArg (Nat.cast : ℕ → ℤ) (recur_base q hq)
      push_cast at h
      linarith
    · obtain ⟨v, rfl⟩ : ∃ v, q = v + 30 := ⟨q - 30, by omega⟩
      have h0 : (b (v + 18) : ℤ) = -2 * b (v + 17) - 2 * b (v + 16) - 2 * b (v + 15) - 2 * b (v + 14) + 3 * b (v + 12) + 4 * b (v + 11) + 4 * b (v + 10) + 4 * b (v + 9) + 3 * b (v + 8) - 2 * b (v + 6) - 2 * b (v + 5) - 2 * b (v + 4) - 2 * b (v + 3) - b (v + 2) := ih (v + 0) (by omega)
      have hd := drec v
      have s2 : (b (v + 32) : ℤ) = b (v + 2) + dv (v + 0) := by
        have h := b_step (v + 2) (le_trans (by decide : 2 ≤ 2) (Nat.le_add_left _ v))
        rw [show v + 2 + 30 = v + 32 from Nat.add_assoc _ _ _,
          show v + 2 - 2 = v + 0 from Nat.add_sub_assoc (by decide : 2 ≤ 2) v] at h
        exact_mod_cast h
      have s3 : (b (v + 33) : ℤ) = b (v + 3) + dv (v + 1) := by
        have h := b_step (v + 3) (le_trans (by decide : 2 ≤ 3) (Nat.le_add_left _ v))
        rw [show v + 3 + 30 = v + 33 from Nat.add_assoc _ _ _,
          show v + 3 - 2 = v + 1 from Nat.add_sub_assoc (by decide : 2 ≤ 3) v] at h
        exact_mod_cast h
      have s4 : (b (v + 34) : ℤ) = b (v + 4) + dv (v + 2) := by
        have h := b_step (v + 4) (le_trans (by decide : 2 ≤ 4) (Nat.le_add_left _ v))
        rw [show v + 4 + 30 = v + 34 from Nat.add_assoc _ _ _,
          show v + 4 - 2 = v + 2 from Nat.add_sub_assoc (by decide : 2 ≤ 4) v] at h
        exact_mod_cast h
      have s5 : (b (v + 35) : ℤ) = b (v + 5) + dv (v + 3) := by
        have h := b_step (v + 5) (le_trans (by decide : 2 ≤ 5) (Nat.le_add_left _ v))
        rw [show v + 5 + 30 = v + 35 from Nat.add_assoc _ _ _,
          show v + 5 - 2 = v + 3 from Nat.add_sub_assoc (by decide : 2 ≤ 5) v] at h
        exact_mod_cast h
      have s6 : (b (v + 36) : ℤ) = b (v + 6) + dv (v + 4) := by
        have h := b_step (v + 6) (le_trans (by decide : 2 ≤ 6) (Nat.le_add_left _ v))
        rw [show v + 6 + 30 = v + 36 from Nat.add_assoc _ _ _,
          show v + 6 - 2 = v + 4 from Nat.add_sub_assoc (by decide : 2 ≤ 6) v] at h
        exact_mod_cast h
      have s8 : (b (v + 38) : ℤ) = b (v + 8) + dv (v + 6) := by
        have h := b_step (v + 8) (le_trans (by decide : 2 ≤ 8) (Nat.le_add_left _ v))
        rw [show v + 8 + 30 = v + 38 from Nat.add_assoc _ _ _,
          show v + 8 - 2 = v + 6 from Nat.add_sub_assoc (by decide : 2 ≤ 8) v] at h
        exact_mod_cast h
      have s9 : (b (v + 39) : ℤ) = b (v + 9) + dv (v + 7) := by
        have h := b_step (v + 9) (le_trans (by decide : 2 ≤ 9) (Nat.le_add_left _ v))
        rw [show v + 9 + 30 = v + 39 from Nat.add_assoc _ _ _,
          show v + 9 - 2 = v + 7 from Nat.add_sub_assoc (by decide : 2 ≤ 9) v] at h
        exact_mod_cast h
      have s10 : (b (v + 40) : ℤ) = b (v + 10) + dv (v + 8) := by
        have h := b_step (v + 10) (le_trans (by decide : 2 ≤ 10) (Nat.le_add_left _ v))
        rw [show v + 10 + 30 = v + 40 from Nat.add_assoc _ _ _,
          show v + 10 - 2 = v + 8 from Nat.add_sub_assoc (by decide : 2 ≤ 10) v] at h
        exact_mod_cast h
      have s11 : (b (v + 41) : ℤ) = b (v + 11) + dv (v + 9) := by
        have h := b_step (v + 11) (le_trans (by decide : 2 ≤ 11) (Nat.le_add_left _ v))
        rw [show v + 11 + 30 = v + 41 from Nat.add_assoc _ _ _,
          show v + 11 - 2 = v + 9 from Nat.add_sub_assoc (by decide : 2 ≤ 11) v] at h
        exact_mod_cast h
      have s12 : (b (v + 42) : ℤ) = b (v + 12) + dv (v + 10) := by
        have h := b_step (v + 12) (le_trans (by decide : 2 ≤ 12) (Nat.le_add_left _ v))
        rw [show v + 12 + 30 = v + 42 from Nat.add_assoc _ _ _,
          show v + 12 - 2 = v + 10 from Nat.add_sub_assoc (by decide : 2 ≤ 12) v] at h
        exact_mod_cast h
      have s14 : (b (v + 44) : ℤ) = b (v + 14) + dv (v + 12) := by
        have h := b_step (v + 14) (le_trans (by decide : 2 ≤ 14) (Nat.le_add_left _ v))
        rw [show v + 14 + 30 = v + 44 from Nat.add_assoc _ _ _,
          show v + 14 - 2 = v + 12 from Nat.add_sub_assoc (by decide : 2 ≤ 14) v] at h
        exact_mod_cast h
      have s15 : (b (v + 45) : ℤ) = b (v + 15) + dv (v + 13) := by
        have h := b_step (v + 15) (le_trans (by decide : 2 ≤ 15) (Nat.le_add_left _ v))
        rw [show v + 15 + 30 = v + 45 from Nat.add_assoc _ _ _,
          show v + 15 - 2 = v + 13 from Nat.add_sub_assoc (by decide : 2 ≤ 15) v] at h
        exact_mod_cast h
      have s16 : (b (v + 46) : ℤ) = b (v + 16) + dv (v + 14) := by
        have h := b_step (v + 16) (le_trans (by decide : 2 ≤ 16) (Nat.le_add_left _ v))
        rw [show v + 16 + 30 = v + 46 from Nat.add_assoc _ _ _,
          show v + 16 - 2 = v + 14 from Nat.add_sub_assoc (by decide : 2 ≤ 16) v] at h
        exact_mod_cast h
      have s17 : (b (v + 47) : ℤ) = b (v + 17) + dv (v + 15) := by
        have h := b_step (v + 17) (le_trans (by decide : 2 ≤ 17) (Nat.le_add_left _ v))
        rw [show v + 17 + 30 = v + 47 from Nat.add_assoc _ _ _,
          show v + 17 - 2 = v + 15 from Nat.add_sub_assoc (by decide : 2 ≤ 17) v] at h
        exact_mod_cast h
      have s18 : (b (v + 48) : ℤ) = b (v + 18) + dv (v + 16) := by
        have h := b_step (v + 18) (le_trans (by decide : 2 ≤ 18) (Nat.le_add_left _ v))
        rw [show v + 18 + 30 = v + 48 from Nat.add_assoc _ _ _,
          show v + 18 - 2 = v + 16 from Nat.add_sub_assoc (by decide : 2 ≤ 18) v] at h
        exact_mod_cast h
      show (b (v + 48) : ℤ) = -2 * b (v + 47) - 2 * b (v + 46) - 2 * b (v + 45) - 2 * b (v + 44) + 3 * b (v + 42) + 4 * b (v + 41) + 4 * b (v + 40) + 4 * b (v + 39) + 3 * b (v + 38) - 2 * b (v + 36) - 2 * b (v + 35) - 2 * b (v + 34) - 2 * b (v + 33) - b (v + 32)
      linear_combination s18 - (-2) * s17 - (-2) * s16 - (-2) * s15 - (-2) * s14 - (3) * s12 - (4) * s11 - (4) * s10 - (4) * s9 - (3) * s8 - (-2) * s6 - (-2) * s5 - (-2) * s4 - (-2) * s3 - (-1) * s2 + h0 + hd

theorem recur : ∀ n : ℕ, 17 < n → (a n : ℤ) = -2 * a (n - 1) - 2 * a (n - 2) - 2 * a (n - 3) - 2 * a (n - 4) + 3 * a (n - 6) + 4 * a (n - 7) + 4 * a (n - 8) + 4 * a (n - 9) + 3 * a (n - 10) - 2 * a (n - 12) - 2 * a (n - 13) - 2 * a (n - 14) - 2 * a (n - 15) - a (n - 16) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 18 := ⟨n - 18, by omega⟩
  rw [show q + 18 - 1 = q + 17 from Nat.add_sub_assoc (by decide : 1 ≤ 18) q, show q + 18 - 2 = q + 16 from Nat.add_sub_assoc (by decide : 2 ≤ 18) q, show q + 18 - 3 = q + 15 from Nat.add_sub_assoc (by decide : 3 ≤ 18) q, show q + 18 - 4 = q + 14 from Nat.add_sub_assoc (by decide : 4 ≤ 18) q, show q + 18 - 6 = q + 12 from Nat.add_sub_assoc (by decide : 6 ≤ 18) q, show q + 18 - 7 = q + 11 from Nat.add_sub_assoc (by decide : 7 ≤ 18) q, show q + 18 - 8 = q + 10 from Nat.add_sub_assoc (by decide : 8 ≤ 18) q, show q + 18 - 9 = q + 9 from Nat.add_sub_assoc (by decide : 9 ≤ 18) q, show q + 18 - 10 = q + 8 from Nat.add_sub_assoc (by decide : 10 ≤ 18) q, show q + 18 - 12 = q + 6 from Nat.add_sub_assoc (by decide : 12 ≤ 18) q, show q + 18 - 13 = q + 5 from Nat.add_sub_assoc (by decide : 13 ≤ 18) q, show q + 18 - 14 = q + 4 from Nat.add_sub_assoc (by decide : 14 ≤ 18) q, show q + 18 - 15 = q + 3 from Nat.add_sub_assoc (by decide : 15 ≤ 18) q, show q + 18 - 16 = q + 2 from Nat.add_sub_assoc (by decide : 16 ≤ 18) q]
  simp only [a_eq_b]
  exact b_recur q

def bk (n k : ℕ) : ℕ := cond (Nat.ble k n) (b (Nat.sub n k)) 0

def ind (n j : ℕ) : ℕ := cond (Nat.beq n j) 1 0

theorem cast_bk (n k : ℕ) : ((bk n k : ℕ) : ℚ) = if k ≤ n then ((b (n - k) : ℕ) : ℚ) else 0 := by
  rw [bk]
  by_cases h : k ≤ n
  · rw [if_pos h, Nat.ble_eq_true_of_le h]
    rfl
  · rw [if_neg h]
    cases hb : Nat.ble k n
    · simp
    · exact absurd (Nat.le_of_ble_eq_true hb) h

theorem cast_ind (n j : ℕ) : ((ind n j : ℕ) : ℚ) = if n = j then 1 else 0 := by
  rw [ind]
  by_cases h : n = j
  · subst h
    rw [Nat.beq_refl, if_pos rfl]
    simp
  · rw [if_neg h, beq_ff _ _ h]
    simp

def gfL (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (b n) (Nat.mul 2 (bk n 1))) (Nat.mul 2 (bk n 2))) (Nat.mul 2 (bk n 3))) (Nat.mul 2 (bk n 4))) (Nat.mul 2 (bk n 12))) (Nat.mul 2 (bk n 13))) (Nat.mul 2 (bk n 14))) (Nat.mul 2 (bk n 15))) (bk n 16)) (ind n 16)) (Nat.mul 2 (ind n 17))

def gfR (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 3 (bk n 6)) (Nat.mul 4 (bk n 7))) (Nat.mul 4 (bk n 8))) (Nat.mul 4 (bk n 9))) (Nat.mul 3 (bk n 10))) (ind n 0)) (Nat.mul 6 (ind n 1))) (Nat.mul 18 (ind n 2))) (Nat.mul 42 (ind n 3))) (Nat.mul 76 (ind n 4))) (Nat.mul 116 (ind n 5))) (Nat.mul 155 (ind n 6))) (Nat.mul 188 (ind n 7))) (Nat.mul 202 (ind n 8))) (Nat.mul 192 (ind n 9))) (Nat.mul 163 (ind n 10))) (Nat.mul 124 (ind n 11))) (Nat.mul 80 (ind n 12))) (Nat.mul 44 (ind n 13))) (Nat.mul 16 (ind n 14))) (Nat.mul 4 (ind n 15))

def gfK : PLift ((allR 18 fun n => Nat.beq (gfL n) (gfR n)) = true) :=
  ⟨by decide +kernel⟩

theorem gf_low (n : ℕ) (hn : n < 18) :
    1 * (b (n) : ℚ) + 2 * (if 1 ≤ n then (b (n - 1) : ℚ) else 0) + 2 * (if 2 ≤ n then (b (n - 2) : ℚ) else 0) + 2 * (if 3 ≤ n then (b (n - 3) : ℚ) else 0) + 2 * (if 4 ≤ n then (b (n - 4) : ℚ) else 0) - 3 * (if 6 ≤ n then (b (n - 6) : ℚ) else 0) - 4 * (if 7 ≤ n then (b (n - 7) : ℚ) else 0) - 4 * (if 8 ≤ n then (b (n - 8) : ℚ) else 0) - 4 * (if 9 ≤ n then (b (n - 9) : ℚ) else 0) - 3 * (if 10 ≤ n then (b (n - 10) : ℚ) else 0) + 2 * (if 12 ≤ n then (b (n - 12) : ℚ) else 0) + 2 * (if 13 ≤ n then (b (n - 13) : ℚ) else 0) + 2 * (if 14 ≤ n then (b (n - 14) : ℚ) else 0) + 2 * (if 15 ≤ n then (b (n - 15) : ℚ) else 0) + 1 * (if 16 ≤ n then (b (n - 16) : ℚ) else 0) =
      (if n = 0 then (1 : ℚ) else 0) * 1 + (if n = 1 then (1 : ℚ) else 0) * 6 + (if n = 2 then (1 : ℚ) else 0) * 18 + (if n = 3 then (1 : ℚ) else 0) * 42 + (if n = 4 then (1 : ℚ) else 0) * 76 + (if n = 5 then (1 : ℚ) else 0) * 116 + (if n = 6 then (1 : ℚ) else 0) * 155 + (if n = 7 then (1 : ℚ) else 0) * 188 + (if n = 8 then (1 : ℚ) else 0) * 202 + (if n = 9 then (1 : ℚ) else 0) * 192 + (if n = 10 then (1 : ℚ) else 0) * 163 + (if n = 11 then (1 : ℚ) else 0) * 124 + (if n = 12 then (1 : ℚ) else 0) * 80 + (if n = 13 then (1 : ℚ) else 0) * 44 + (if n = 14 then (1 : ℚ) else 0) * 16 + (if n = 15 then (1 : ℚ) else 0) * 4 - (if n = 16 then (1 : ℚ) else 0) * 1 - (if n = 17 then (1 : ℚ) else 0) * 2 := by
  have h := (allR_iff _ _).1 gfK.down n hn
  rw [Nat.beq_eq] at h
  have hq := congrArg (Nat.cast : ℕ → ℚ) h
  simp only [gfL, gfR, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero, cast_bk, cast_ind] at hq
  linarith

theorem gf_high (q : ℕ) :
    1 * (b (q + 18) : ℚ) + 2 * (if 1 ≤ q + 18 then (b (q + 18 - 1) : ℚ) else 0) + 2 * (if 2 ≤ q + 18 then (b (q + 18 - 2) : ℚ) else 0) + 2 * (if 3 ≤ q + 18 then (b (q + 18 - 3) : ℚ) else 0) + 2 * (if 4 ≤ q + 18 then (b (q + 18 - 4) : ℚ) else 0) - 3 * (if 6 ≤ q + 18 then (b (q + 18 - 6) : ℚ) else 0) - 4 * (if 7 ≤ q + 18 then (b (q + 18 - 7) : ℚ) else 0) - 4 * (if 8 ≤ q + 18 then (b (q + 18 - 8) : ℚ) else 0) - 4 * (if 9 ≤ q + 18 then (b (q + 18 - 9) : ℚ) else 0) - 3 * (if 10 ≤ q + 18 then (b (q + 18 - 10) : ℚ) else 0) + 2 * (if 12 ≤ q + 18 then (b (q + 18 - 12) : ℚ) else 0) + 2 * (if 13 ≤ q + 18 then (b (q + 18 - 13) : ℚ) else 0) + 2 * (if 14 ≤ q + 18 then (b (q + 18 - 14) : ℚ) else 0) + 2 * (if 15 ≤ q + 18 then (b (q + 18 - 15) : ℚ) else 0) + 1 * (if 16 ≤ q + 18 then (b (q + 18 - 16) : ℚ) else 0) =
      (if q + 18 = 0 then (1 : ℚ) else 0) * 1 + (if q + 18 = 1 then (1 : ℚ) else 0) * 6 + (if q + 18 = 2 then (1 : ℚ) else 0) * 18 + (if q + 18 = 3 then (1 : ℚ) else 0) * 42 + (if q + 18 = 4 then (1 : ℚ) else 0) * 76 + (if q + 18 = 5 then (1 : ℚ) else 0) * 116 + (if q + 18 = 6 then (1 : ℚ) else 0) * 155 + (if q + 18 = 7 then (1 : ℚ) else 0) * 188 + (if q + 18 = 8 then (1 : ℚ) else 0) * 202 + (if q + 18 = 9 then (1 : ℚ) else 0) * 192 + (if q + 18 = 10 then (1 : ℚ) else 0) * 163 + (if q + 18 = 11 then (1 : ℚ) else 0) * 124 + (if q + 18 = 12 then (1 : ℚ) else 0) * 80 + (if q + 18 = 13 then (1 : ℚ) else 0) * 44 + (if q + 18 = 14 then (1 : ℚ) else 0) * 16 + (if q + 18 = 15 then (1 : ℚ) else 0) * 4 - (if q + 18 = 16 then (1 : ℚ) else 0) * 1 - (if q + 18 = 17 then (1 : ℚ) else 0) * 2 := by
  have h : (b (q + 18) : ℤ) = -2 * b (q + 17) - 2 * b (q + 16) - 2 * b (q + 15) - 2 * b (q + 14) + 3 * b (q + 12) + 4 * b (q + 11) + 4 * b (q + 10) + 4 * b (q + 9) + 3 * b (q + 8) - 2 * b (q + 6) - 2 * b (q + 5) - 2 * b (q + 4) - 2 * b (q + 3) - b (q + 2) := b_recur (q + 0)
  have hq := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at hq
  simp only [show q + 18 - 1 = q + 17 from Nat.add_sub_assoc (by decide : 1 ≤ 18) q, show q + 18 - 2 = q + 16 from Nat.add_sub_assoc (by decide : 2 ≤ 18) q, show q + 18 - 3 = q + 15 from Nat.add_sub_assoc (by decide : 3 ≤ 18) q, show q + 18 - 4 = q + 14 from Nat.add_sub_assoc (by decide : 4 ≤ 18) q, show q + 18 - 6 = q + 12 from Nat.add_sub_assoc (by decide : 6 ≤ 18) q, show q + 18 - 7 = q + 11 from Nat.add_sub_assoc (by decide : 7 ≤ 18) q, show q + 18 - 8 = q + 10 from Nat.add_sub_assoc (by decide : 8 ≤ 18) q, show q + 18 - 9 = q + 9 from Nat.add_sub_assoc (by decide : 9 ≤ 18) q, show q + 18 - 10 = q + 8 from Nat.add_sub_assoc (by decide : 10 ≤ 18) q, show q + 18 - 12 = q + 6 from Nat.add_sub_assoc (by decide : 12 ≤ 18) q, show q + 18 - 13 = q + 5 from Nat.add_sub_assoc (by decide : 13 ≤ 18) q, show q + 18 - 14 = q + 4 from Nat.add_sub_assoc (by decide : 14 ≤ 18) q, show q + 18 - 15 = q + 3 from Nat.add_sub_assoc (by decide : 15 ≤ 18) q, show q + 18 - 16 = q + 2 from Nat.add_sub_assoc (by decide : 16 ≤ 18) q, show 1 ≤ q + 18 from le_trans (by decide : 1 ≤ 18) (Nat.le_add_left 18 q), show 2 ≤ q + 18 from le_trans (by decide : 2 ≤ 18) (Nat.le_add_left 18 q), show 3 ≤ q + 18 from le_trans (by decide : 3 ≤ 18) (Nat.le_add_left 18 q), show 4 ≤ q + 18 from le_trans (by decide : 4 ≤ 18) (Nat.le_add_left 18 q), show 6 ≤ q + 18 from le_trans (by decide : 6 ≤ 18) (Nat.le_add_left 18 q), show 7 ≤ q + 18 from le_trans (by decide : 7 ≤ 18) (Nat.le_add_left 18 q), show 8 ≤ q + 18 from le_trans (by decide : 8 ≤ 18) (Nat.le_add_left 18 q), show 9 ≤ q + 18 from le_trans (by decide : 9 ≤ 18) (Nat.le_add_left 18 q), show 10 ≤ q + 18 from le_trans (by decide : 10 ≤ 18) (Nat.le_add_left 18 q), show 12 ≤ q + 18 from le_trans (by decide : 12 ≤ 18) (Nat.le_add_left 18 q), show 13 ≤ q + 18 from le_trans (by decide : 13 ≤ 18) (Nat.le_add_left 18 q), show 14 ≤ q + 18 from le_trans (by decide : 14 ≤ 18) (Nat.le_add_left 18 q), show 15 ≤ q + 18 from le_trans (by decide : 15 ≤ 18) (Nat.le_add_left 18 q), show 16 ≤ q + 18 from le_trans (by decide : 16 ≤ 18) (Nat.le_add_left 18 q), show ¬ q + 18 = 0 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 18) (Nat.le_add_left 18 q)), show ¬ q + 18 = 1 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 1 < 18) (Nat.le_add_left 18 q)), show ¬ q + 18 = 2 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 2 < 18) (Nat.le_add_left 18 q)), show ¬ q + 18 = 3 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 3 < 18) (Nat.le_add_left 18 q)), show ¬ q + 18 = 4 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 4 < 18) (Nat.le_add_left 18 q)), show ¬ q + 18 = 5 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 5 < 18) (Nat.le_add_left 18 q)), show ¬ q + 18 = 6 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 6 < 18) (Nat.le_add_left 18 q)), show ¬ q + 18 = 7 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 7 < 18) (Nat.le_add_left 18 q)), show ¬ q + 18 = 8 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 8 < 18) (Nat.le_add_left 18 q)), show ¬ q + 18 = 9 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 9 < 18) (Nat.le_add_left 18 q)), show ¬ q + 18 = 10 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 10 < 18) (Nat.le_add_left 18 q)), show ¬ q + 18 = 11 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 11 < 18) (Nat.le_add_left 18 q)), show ¬ q + 18 = 12 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 12 < 18) (Nat.le_add_left 18 q)), show ¬ q + 18 = 13 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 13 < 18) (Nat.le_add_left 18 q)), show ¬ q + 18 = 14 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 14 < 18) (Nat.le_add_left 18 q)), show ¬ q + 18 = 15 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 15 < 18) (Nat.le_add_left 18 q)), show ¬ q + 18 = 16 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 16 < 18) (Nat.le_add_left 18 q)), show ¬ q + 18 = 17 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 17 < 18) (Nat.le_add_left 18 q)), if_true, if_false]
  linear_combination (1) * hq

open PowerSeries in
theorem gf_den (A : ℚ⟦X⟧) : A * ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) ^ 2) = C 1 * A + C 2 * (A * X ^ 1) + C 2 * (A * X ^ 2) + C 2 * (A * X ^ 3) + C 2 * (A * X ^ 4) - C 3 * (A * X ^ 6) - C 4 * (A * X ^ 7) - C 4 * (A * X ^ 8) - C 4 * (A * X ^ 9) - C 3 * (A * X ^ 10) + C 2 * (A * X ^ 12) + C 2 * (A * X ^ 13) + C 2 * (A * X ^ 14) + C 2 * (A * X ^ 15) + C 1 * (A * X ^ 16) := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
theorem gf_num : (-2 * X ^ 17 - X ^ 16 + 4 * X ^ 15 + 16 * X ^ 14 + 44 * X ^ 13 + 80 * X ^ 12 + 124 * X ^ 11 + 163 * X ^ 10 + 192 * X ^ 9 + 202 * X ^ 8 + 188 * X ^ 7 + 155 * X ^ 6 + 116 * X ^ 5 + 76 * X ^ 4 + 42 * X ^ 3 + 18 * X ^ 2 + 6 * X + 1 : ℚ⟦X⟧) = X ^ 0 * C 1 + X ^ 1 * C 6 + X ^ 2 * C 18 + X ^ 3 * C 42 + X ^ 4 * C 76 + X ^ 5 * C 116 + X ^ 6 * C 155 + X ^ 7 * C 188 + X ^ 8 * C 202 + X ^ 9 * C 192 + X ^ 10 * C 163 + X ^ 11 * C 124 + X ^ 12 * C 80 + X ^ 13 * C 44 + X ^ 14 * C 16 + X ^ 15 * C 4 - X ^ 16 * C 1 - X ^ 17 * C 2 := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) ^ 2) =
      -2 * X ^ 17 - X ^ 16 + 4 * X ^ 15 + 16 * X ^ 14 + 44 * X ^ 13 + 80 * X ^ 12 + 124 * X ^ 11 + 163 * X ^ 10 + 192 * X ^ 9 + 202 * X ^ 8 + 188 * X ^ 7 + 155 * X ^ 6 + 116 * X ^ 5 + 76 * X ^ 4 + 42 * X ^ 3 + 18 * X ^ 2 + 6 * X + 1 := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  rw [gf_den A, gf_num]
  ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, a_eq_b]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 18 with hn | hn
  · linarith [gf_low n hn]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 18 := ⟨n - 18, by omega⟩
    linarith [gf_high q]

end Count
end OMA.S_oeis_a312773
theorem OMA.solution : type_of% @OMA.S_oeis_a312773.main :=
  ⟨OMA.S_oeis_a312773.Count.gf, OMA.S_oeis_a312773.Count.recur⟩
