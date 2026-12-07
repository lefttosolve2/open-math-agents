import OMAStatements.S_oeis_a021011

namespace P1A021011

def bt : ℕ → ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
  | 0 => (6, 11, 20, 36, 65, 117)
  | n + 1 => ((bt n).2.1, (bt n).2.2.1, (bt n).2.2.2.1, (bt n).2.2.2.2.1, (bt n).2.2.2.2.2,
      (bt n).1 + (bt n).2.2.2.1 - (bt n).2.2.2.2.1 + 2 * (bt n).2.2.2.2.2)

def b (n : ℕ) : ℤ := (bt n).1
lemma b_rec (n : ℕ) : b (n + 6) = b n + b (n + 3) - b (n + 4) + 2 * b (n + 5) := rfl
def D (n : ℕ) : ℤ := b (n + 1) ^ 2 - b n * b (n + 2)

lemma D_rec (n : ℕ) : D (n + 15) = -D n - D (n + 2) - D (n + 4) + 6 * D (n + 5) - 3 * D (n + 7) + 4 * D (n + 8)
    + 7 * D (n + 9) - 8 * D (n + 10) - 2 * D (n + 11) - 2 * D (n + 13) + D (n + 14) := by
  have h17 : b (n + 17) = b (n + 11) + b (n + 14) - b (n + 15) + 2 * b (n + 16) := b_rec (n + 11)
  have h16 : b (n + 16) = b (n + 10) + b (n + 13) - b (n + 14) + 2 * b (n + 15) := b_rec (n + 10)
  have h15 : b (n + 15) = b (n + 9) + b (n + 12) - b (n + 13) + 2 * b (n + 14) := b_rec (n + 9)
  have h14 : b (n + 14) = b (n + 8) + b (n + 11) - b (n + 12) + 2 * b (n + 13) := b_rec (n + 8)
  have h13 : b (n + 13) = b (n + 7) + b (n + 10) - b (n + 11) + 2 * b (n + 12) := b_rec (n + 7)
  have h12 : b (n + 12) = b (n + 6) + b (n + 9) - b (n + 10) + 2 * b (n + 11) := b_rec (n + 6)
  have h11 : b (n + 11) = b (n + 5) + b (n + 8) - b (n + 9) + 2 * b (n + 10) := b_rec (n + 5)
  have h10 : b (n + 10) = b (n + 4) + b (n + 7) - b (n + 8) + 2 * b (n + 9) := b_rec (n + 4)
  have h9 : b (n + 9) = b (n + 3) + b (n + 6) - b (n + 7) + 2 * b (n + 8) := b_rec (n + 3)
  have h8 : b (n + 8) = b (n + 2) + b (n + 5) - b (n + 6) + 2 * b (n + 7) := b_rec (n + 2)
  have h7 : b (n + 7) = b (n + 1) + b (n + 4) - b (n + 5) + 2 * b (n + 6) := b_rec (n + 1)
  have h6 : b (n + 6) = b n + b (n + 3) - b (n + 4) + 2 * b (n + 5) := b_rec n
  simp only [D, Nat.add_assoc]; rw [h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6]; ring

def dot : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

def qf : List (List ℤ) → List ℤ → ℤ
  | (d :: u) :: rs, x :: xs => x * (d * x + 2 * dot u xs) + qf rs xs
  | _, _ => 0

def tri : ℕ → List (List ℤ) → Bool
  | 0, [] => true
  | n + 1, r :: rs => decide (r.length = n + 1) && tri n rs
  | _, _ => false

def scaleM (c : ℤ) (M : List (List ℤ)) : List (List ℤ) := M.map (List.map (c * ·))

def addM : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | r1 :: rs1, r2 :: rs2 => List.zipWith (· + ·) r1 r2 :: addM rs1 rs2
  | _, _ => []

def symProd : List ℤ → List ℤ → List (List ℤ)
  | a :: as, b :: bs => (2 * a * b :: List.zipWith (fun x y => a * y + b * x) as bs) :: symProd as bs
  | _, _ => []

def rank1 (c : ℤ) : List ℤ → List (List ℤ)
  | a :: as => (c * a * a :: as.map (c * a * ·)) :: rank1 c as
  | [] => []

def splitLast : List (List ℤ) → List (List ℤ) × List ℤ × ℤ
  | [[m]] => ([], [], m)
  | r :: rs => let p := splitLast rs; (r.dropLast :: p.1, r.getLastD 0 :: p.2.1, p.2.2)
  | _ => ([], [], 0)

def bRow (p d a : ℤ) : List ℤ → List ℤ → Option (List ℤ)
  | [], [] => some []
  | r :: rs, b :: bs =>
    let num := d * r - a * b
    let q := num / p
    if p * q == num then (bRow p d a rs bs).map (q :: ·) else none
  | _, _ => none

def bSchur (p d : ℤ) : List ℤ → List (List ℤ) → Option (List (List ℤ))
  | [], [] => some []
  | a :: as, r :: rs =>
    match bRow p d a r (a :: as), bSchur p d as rs with
    | some r''', some rs''' => some (r''' :: rs''')
    | _, _ => none
  | _, _ => none

def bChol : ℕ → ℤ → List (List ℤ) → Bool
  | 0, _, [] => true
  | n + 1, p, (d :: u) :: rs =>
    decide (0 < d) && match bSchur p d u rs with | some M''' => bChol n d M''' | none => false
  | _, _, _ => false

lemma dot_map (c : ℤ) : ∀ u v, dot (u.map (c * ·)) v = c * dot u v
  | [], _ => by simp [dot]
  | _ :: _, [] => by simp [dot]
  | a :: as, x :: xs => by simp only [List.map_cons, dot, dot_map c as xs]; ring

lemma qf_scaleM (c : ℤ) : ∀ M v, qf (scaleM c M) v = c * qf M v
  | [], _ => by simp [scaleM, qf]
  | _ :: _, [] => by simp [scaleM, qf]
  | [] :: _, _ :: _ => by simp [scaleM, qf]
  | (d :: u) :: rs, x :: xs => by
    have ih := qf_scaleM c rs xs; simp only [scaleM, List.map_cons, qf, dot_map] at ih ⊢; rw [ih]; ring

lemma dot_zipAdd : ∀ a b v, a.length = b.length → dot (List.zipWith (· + ·) a b) v = dot a v + dot b v
  | [], [], _, _ => by simp [dot]
  | a :: as, b :: bs, [], _ => by simp [dot]
  | a :: as, b :: bs, x :: xs, h => by simp only [List.zipWith_cons_cons, dot, dot_zipAdd as bs xs (by simpa using h)]; ring
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

lemma qf_addM : ∀ n A B v, tri n A = true → tri n B = true → qf (addM A B) v = qf A v + qf B v
  | 0, [], [], _, _, _ => by simp [addM, qf]
  | n + 1, (da :: ua) :: ra, (db :: ub) :: rb, x :: xs, ha, hb => by
    simp only [tri, Bool.and_eq_true, decide_eq_true_eq, List.length_cons, Nat.succ.injEq] at ha hb
    simp only [addM, List.zipWith_cons_cons, qf, dot_zipAdd ua ub xs (ha.1.trans hb.1.symm), qf_addM n ra rb xs ha.2 hb.2]; ring
  | n + 1, _ :: _, _ :: _, [], _, _ => by simp [addM, qf]
  | 0, _, _ :: _, _, _, hb | _ + 1, _, [], _, _, hb | _ + 1, _, [] :: _, _, _, hb => by simp [tri] at hb
  | 0, _ :: _, _, _, ha, _ | _ + 1, [], _, _, ha, _ | _ + 1, [] :: _, _, _, ha, _ => by simp [tri] at ha

lemma dot_zipSym (a b : ℤ) : ∀ as bs v, as.length = bs.length →
    dot (List.zipWith (fun x y => a * y + b * x) as bs) v = a * dot bs v + b * dot as v
  | [], [], _, _ => by simp [dot]
  | _ :: _, _ :: _, [], _ => by simp [dot]
  | x :: xs, y :: ys, z :: zs, h => by simp only [List.zipWith_cons_cons, dot, dot_zipSym a b xs ys zs (by simpa using h)]; ring
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

lemma qf_symProd : ∀ a b v, a.length = b.length → qf (symProd a b) v = 2 * dot a v * dot b v
  | [], [], _, _ => by simp [symProd, qf, dot]
  | _ :: _, _ :: _, [], _ => by simp [symProd, qf, dot]
  | a :: as, b :: bs, x :: xs, h => by
    simp only [symProd, qf, dot, dot_zipSym a b as bs xs (by simpa using h), qf_symProd as bs xs (by simpa using h)]; ring
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

lemma qf_rank1 (c : ℤ) : ∀ a v, qf (rank1 c a) v = c * (dot a v) ^ 2
  | [], _ => by simp [rank1, qf, dot]
  | _ :: _, [] => by simp [rank1, qf, dot]
  | a :: as, x :: xs => by simp only [rank1, qf, dot, dot_map, qf_rank1 c as xs]; ring

lemma dot_snoc (z : ℤ) : ∀ u ys, u.length = ys.length + 1 →
    dot u (ys ++ [z]) = dot u.dropLast ys + u.getLastD 0 * z
  | [a], [], _ => by simp [dot]
  | a :: b :: bs, y :: ys, h => by
    have ih := dot_snoc z (b :: bs) ys (by simpa using h)
    have hgl : (a :: b :: bs).getLastD 0 = (b :: bs).getLastD 0 := by simp [List.getLastD]
    simp only [List.cons_append, dot, List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs), hgl, ih]; ring
  | [], _, h | [_], _ :: _, h | _ :: _ :: _, [], h => by simp at h

lemma qf_snoc (z : ℤ) : ∀ n M ys, tri (n + 1) M = true → ys.length = n →
    qf M (ys ++ [z]) = qf (splitLast M).1 ys + 2 * z * dot (splitLast M).2.1 ys + (splitLast M).2.2 * z ^ 2
  | 0, [[m]], [], _, _ => by simp [splitLast, qf, dot]; ring
  | n + 1, (d :: u) :: rs, y :: ys, hM, hys => by
    simp only [tri, Bool.and_eq_true, decide_eq_true_eq, List.length_cons, Nat.succ.injEq] at hM
    have hne : rs ≠ [] := by cases rs with | nil => simp [tri] at hM | cons _ _ => exact List.cons_ne_nil _ _
    have hsp : splitLast ((d :: u) :: rs) = ((d :: u).dropLast :: (splitLast rs).1, (d :: u).getLastD 0 :: (splitLast rs).2.1, (splitLast rs).2.2) := by
      cases rs with | nil => exact absurd rfl hne | cons _ _ => simp [splitLast]
    have hune : u ≠ [] := by cases u with | nil => simp at hM | cons _ _ => exact List.cons_ne_nil _ _
    have hdl : (d :: u).dropLast = d :: u.dropLast := List.dropLast_cons_of_ne_nil hune
    have hgl : (d :: u).getLastD 0 = u.getLastD 0 := by cases u with | nil => exact absurd rfl hune | cons _ _ => rfl
    have ih := qf_snoc z n rs ys hM.2 (by simpa using hys)
    have hds := dot_snoc z u ys (by simp at hys; omega)
    rw [hsp, hdl, hgl]; simp only [List.cons_append, qf, dot, hds, ih]; ring
  | 0, [], _, hM, _ | 0, [] :: _, _, hM, _ | 0, (_ :: _ :: _) :: _, _, hM, _ | 0, _ :: _ :: _, _, hM, _
  | _ + 1, [], _, hM, _ | _ + 1, [] :: _, _, hM, _ => by simp [tri] at hM
  | 0, _, _ :: _, _, hys | _ + 1, _, [], _, hys => by simp at hys

lemma bRow_spec (p d a : ℤ) : ∀ r b r''', bRow p d a r b = some r''' →
    r'''.length = r.length ∧ ∀ v, p * dot r''' v = d * dot r v - a * dot b v
  | [], [], r''', h => by simp [bRow] at h; subst h; simp [dot]
  | r :: rs, b :: bs, r''', h => by
    simp only [bRow] at h
    split_ifs at h with hq
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨rt, hrt, rfl⟩ := h
    obtain ⟨hl, hd⟩ := bRow_spec p d a rs bs rt hrt
    simp only [beq_iff_eq] at hq
    refine ⟨by simp [hl], fun v => ?_⟩
    cases v with
    | nil => simp [dot]
    | cons x xs => simp only [dot]; have := hd xs; linear_combination x * hq + this
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [bRow] at h

lemma bSchur_spec (p d : ℤ) : ∀ n u rs M''', tri n rs = true → bSchur p d u rs = some M''' →
    tri n M''' = true ∧ ∀ v, p * qf M''' v = d * qf rs v - (dot u v) ^ 2
  | 0, [], [], M''', _, h => by simp [bSchur] at h; subst h; exact ⟨rfl, fun v => by cases v <;> simp [qf, dot]⟩
  | n + 1, a :: as, (r0 :: rt) :: rs, M''', ht, h => by
    simp only [tri, Bool.and_eq_true, decide_eq_true_eq, List.length_cons, Nat.succ.injEq] at ht
    cases hr''' : bRow p d a (r0 :: rt) (a :: as) with
    | none => simp [bSchur, hr'''] at h
    | some r''' =>
      cases hrs''' : bSchur p d as rs with
      | none => simp [bSchur, hr''', hrs'''] at h
      | some rs''' =>
        simp only [bSchur, hr''', hrs''', Option.some.injEq] at h; subst h
        simp only [bRow] at hr'''
        split_ifs at hr''' with hq0
        simp only [Option.map_eq_some_iff] at hr'''
        obtain ⟨qt, hqt, rfl⟩ := hr'''
        simp only [beq_iff_eq] at hq0
        obtain ⟨hl, hdot⟩ := bRow_spec p d a rt as qt hqt
        obtain ⟨ht''', hqf⟩ := bSchur_spec p d n as rs rs''' ht.2 hrs'''
        refine ⟨by simp [tri, hl, ht.1, ht'''], fun v => ?_⟩
        cases v with
        | nil => simp [qf, dot]
        | cons x xs =>
          simp only [qf, dot]
          have h1 := hdot xs; have h2 := hqf xs
          linear_combination x ^ 2 * hq0 + 2 * x * h1 + h2
  | 0, _ :: _, [], _, _, h | _ + 1, [], _ :: _, _, _, h => by simp [bSchur] at h
  | 0, _, _ :: _, _, ht, _ | _ + 1, _, [], _, ht, _ | _ + 1, _, [] :: _, _, ht, _ => by simp [tri] at ht

lemma bChol_nonneg : ∀ n p M, 0 < p → tri n M = true → bChol n p M = true → ∀ v, 0 ≤ qf M v
  | 0, _, [], _, _, _, v => by cases v <;> simp [qf]
  | n + 1, p, (d :: u) :: rs, hp, ht, hc, v => by
    simp only [tri, Bool.and_eq_true, decide_eq_true_eq] at ht
    simp only [bChol, Bool.and_eq_true, decide_eq_true_eq] at hc
    cases hm : bSchur p d u rs with
    | none => simp [hm] at hc
    | some M''' =>
      simp only [hm] at hc
      obtain ⟨ht''', hqf⟩ := bSchur_spec p d n u rs M''' ht.2 hm
      have ih := bChol_nonneg n d M''' hc.1 ht''' hc.2
      cases v with
      | nil => simp [qf]
      | cons x xs =>
        have h1 := ih xs; have h2 := hqf xs
        have hmul : 0 ≤ d * qf ((d :: u) :: rs) (x :: xs) := by
          simp only [qf]; nlinarith [sq_nonneg (d * x + dot u xs), mul_nonneg hp.le h1]
        exact nonneg_of_mul_nonneg_right hmul hc.1
  | 0, _, _ :: _, _, ht, _, _ | _ + 1, _, [], _, ht, _, _ | _ + 1, _, [] :: _, _, ht, _, _ => by simp [tri] at ht

def Mv : List (List ℤ) := [
  [21422055890,4830850300,9195167914,8083042860,27183486530,-12933531902,-17705452120,-16598323977,3312448095,-40040320414,-17293514453,-1749162781,-10817639017,2895592746,-4149276055],
  [43256040843,10122840242,4078620452,4009340199,14637297166,-16191320668,-26006146100,-69211668634,-4571905102,-307346744,-12444952087,4943321251,-6851385012,2166208522],
  [89566721716,18773590819,-818355548,33529534642,31405557939,-72115074127,-33909548633,-105691582386,-48497807056,-5792206812,-27654289318,2118779289,-9254885050],
  [171456875589,18315641403,-119800276588,99320963111,125077375653,-216604807709,-121989638801,-40901111195,-51082875355,3585975152,-21228812008,-7354608575],
  [382347033003,-65478300430,-281393578061,257545221724,258163602420,-529885644088,-120516470338,-43823248538,-105249372791,43657471904,-58509994541],
  [175091087064,-30291637890,-187492742181,97719837993,98411907607,25303403825,36073197047,-2792110412,9368069920,9121905664],
  [359593586172,-124343586540,-356438087643,311154708125,46087812929,4562905391,74963593528,-47624012237,37662075271],
  [487733907281,57670342644,-391742965539,-57772508964,-75991387852,-37314332882,10188629683,-41053892801],
  [695601308451,-279572107048,-46394861297,64793591541,-110048129528,84336656642,-44669673017],
  [1000000000000,256283619871,95346574172,192200522378,-60341904278,104912890323],
  [77545900155,21605574906,53086089631,-14109807159,26570690926],
  [26873327486,6026316183,5087084603,7615554359],
  [46020014342,-18657303999,21605165719],
  [11255617811,-8017413234],
  [11441893489]
]

def cv : List ℤ := [-1, 0, -1, 0, -1, 6, 0, -3, 4, 7, -8, -2, 0, -2, 1]
def shiftM : List (List ℤ) :=
  let p := splitLast Mv
  addM (addM (List.replicate 15 0 :: p.1) (symProd cv (0 :: p.2.1))) (rank1 p.2.2 cv)
def Ml : List (List ℤ) := addM (scaleM 81 Mv) (scaleM (-25) shiftM)
def Md : List (List ℤ) :=
  match scaleM 217 Mv with | (d :: u) :: rs => ((d - 1250000000000) :: u) :: rs | _ => []

set_option maxRecDepth 200000 in
lemma hMl : bChol 15 1 Ml = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma hMd : bChol 15 1 Md = true := by decide +kernel
lemma htriV : tri 15 Mv = true := by decide
lemma htriL : tri 15 Ml = true := by decide
lemma htriD : tri 15 Md = true := by decide
lemma htriS : tri 15 shiftM = true := by decide
lemma htriP : tri 15 (List.replicate 15 0 :: (splitLast Mv).1) = true := by decide
lemma htriSym : tri 15 (symProd cv (0 :: (splitLast Mv).2.1)) = true := by decide
lemma htriR : tri 15 (rank1 (splitLast Mv).2.2 cv) = true := by decide
lemma htriAdd : tri 15 (addM (List.replicate 15 0 :: (splitLast Mv).1) (symProd cv (0 :: (splitLast Mv).2.1))) = true := by decide
lemma htri81 : tri 15 (scaleM 81 Mv) = true := by decide
lemma htri25 : tri 15 (scaleM (-25) shiftM) = true := by decide

lemma lyap (y0 : ℤ) (ys : List ℤ) (hys : ys.length = 14) :
    25 * qf Mv (ys ++ [dot cv (y0 :: ys)]) ≤ 81 * qf Mv (y0 :: ys) := by
  have h := bChol_nonneg 15 1 Ml (by decide) htriL hMl (y0 :: ys)
  rw [Ml, qf_addM 15 _ _ _ htri81 htri25, qf_scaleM, qf_scaleM, shiftM,
    qf_addM 15 _ _ _ htriAdd htriR, qf_addM 15 _ _ _ htriP htriSym,
    qf_symProd _ _ _ (by decide), qf_rank1] at h
  rw [qf_snoc (dot cv (y0 :: ys)) 14 Mv ys htriV hys]
  have h0 : qf (List.replicate 15 0 :: (splitLast Mv).1) (y0 :: ys) = qf (splitLast Mv).1 ys := by
    have : dot (List.replicate 14 (0 : ℤ)) ys = 0 := by
      clear h hys; generalize (14 : ℕ) = k; induction k generalizing ys with
      | zero => simp [dot]
      | succ k ih => cases ys with | nil => simp [dot] | cons a as => simp [List.replicate_succ, dot, ih]
    rw [List.replicate_succ, qf, this]; ring
  have hw : dot (0 :: (splitLast Mv).2.1) (y0 :: ys) = dot (splitLast Mv).2.1 ys := by simp [dot]
  rw [h0, hw] at h; linarith

lemma dbound (y0 : ℤ) (ys : List ℤ) : 1250000000000 * y0 ^ 2 ≤ 217 * qf Mv (y0 :: ys) := by
  have h := bChol_nonneg 15 1 Md (by decide) htriD hMd (y0 :: ys)
  have heq : qf Md (y0 :: ys) = 217 * qf Mv (y0 :: ys) - 1250000000000 * y0 ^ 2 := by
    have h1 := qf_scaleM 217 Mv (y0 :: ys)
    have h2 : qf Md (y0 :: ys) = qf (scaleM 217 Mv) (y0 :: ys) - 1250000000000 * y0 ^ 2 := by
      simp only [Md, scaleM, Mv, List.map_cons, qf]; ring
    linarith
  linarith

def Dv (n : ℕ) : List ℤ := (List.range 15).map (fun i => D (n + i))

lemma Dv_succ (n : ℕ) : Dv (n + 1) = (Dv n).tail ++ [dot cv (Dv n)] := by
  have h : dot cv (Dv n) = D (n + 15) := by
    rw [D_rec n]; simp [cv, Dv, List.range_succ_eq_map, dot]; ring
  rw [h]; simp [Dv, List.range_succ_eq_map, Nat.add_left_comm, Nat.add_comm]

set_option maxRecDepth 20000 in
lemma early : ∀ n < 30, 0 < b n ∧ -b n < 2 * D n ∧ 2 * D n ≤ b n := by decide

set_option maxRecDepth 20000 in
lemma base30 : 0 < b 30 ∧ 9 * b 30 + 5 ≤ 5 * b 31 ∧ qf Mv (Dv 30) ≤ 1430000000 * b 30 ^ 2 := by decide +kernel

lemma invar (n : ℕ) (hn : 30 ≤ n) : 0 < b n ∧ 9 * b n + 5 ≤ 5 * b (n + 1) ∧ qf Mv (Dv n) ≤ 1430000000 * b n ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => exact base30
  | succ k _ ih =>
    obtain ⟨hp, hg, hV⟩ := ih
    have hd := dbound (D k) (Dv k).tail
    have hD : Dv k = D k :: (Dv k).tail := rfl
    rw [← hD] at hd
    have hsq : (2 * D k) ^ 2 < b k ^ 2 := by nlinarith [pow_pos hp 2]
    have h2D : 2 * D k < b k := by nlinarith
    have hp1 : 0 < b (k + 1) := by linarith
    have eD : D k = b (k + 1) ^ 2 - b k * b (k + 2) := rfl
    have hkey : 0 < b k * (5 * b (k + 2) - (9 * b (k + 1) + 5)) := by
      have : b k * (5 * b (k + 2) - (9 * b (k + 1) + 5)) =
          (5 * b (k + 1) - 9 * b k - 5) * b (k + 1) + 5 * (b (k + 1) - b k) - 5 * D k := by rw [eD]; ring
      nlinarith [mul_nonneg (show 0 ≤ 5 * b (k + 1) - 9 * b k - 5 by linarith) hp1.le]
    have hg1 : 9 * b (k + 1) + 5 ≤ 5 * b (k + 2) := by nlinarith
    have hL := lyap (D k) (Dv k).tail (by simp [Dv])
    rw [← hD, ← Dv_succ k] at hL
    exact ⟨hp1, hg1, by nlinarith⟩

lemma window (n : ℕ) : 0 < b n ∧ -b n < 2 * D n ∧ 2 * D n ≤ b n := by
  rcases Nat.lt_or_ge n 30 with hn | hn
  · exact early n hn
  · obtain ⟨hp, -, hV⟩ := invar n hn
    have hd := dbound (D n) (Dv n).tail
    have hD : Dv n = D n :: (Dv n).tail := rfl
    rw [← hD] at hd
    have hsq : (2 * D n) ^ 2 < b n ^ 2 := by nlinarith [pow_pos hp 2]
    exact ⟨hp, by nlinarith, by nlinarith⟩

lemma ceil_lem (x y m : ℤ) (hy : 0 < y) (h1 : -y < 2 * (x - y * m)) (h2 : 2 * (x - y * m) ≤ y) :
    ⌈(x : ℚ) / (y : ℚ) - 1 / 2⌉ = m := by
  have hy''' : (0 : ℚ) < y := by exact_mod_cast hy
  have h1''' : -(y : ℚ) < 2 * ((x : ℚ) - (y : ℚ) * (m : ℚ)) := by exact_mod_cast h1
  have h2''' : 2 * ((x : ℚ) - (y : ℚ) * (m : ℚ)) ≤ (y : ℚ) := by exact_mod_cast h2
  rw [Int.ceil_eq_iff]
  exact ⟨by have : (m : ℚ) - 1 / 2 < x / y := by rw [lt_div_iff₀ hy''']; linarith
            linarith,
         by have : (x : ℚ) / y ≤ m + 1 / 2 := by rw [div_le_iff₀ hy''']; linarith
            linarith⟩

end P1A021011

open OMA.S_oeis_a021011 P1A021011 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a021011.main := by
  have ha : ∀ n, a n = b n ∧ a (n + 1) = b (n + 1) := fun n => by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨hp, h1, h2⟩ := window k
      show ⌈((a (k + 1) : ℚ) ^ 2 / (a k : ℚ)) - 1 / 2⌉ = b (k + 2)
      rw [ih.1, ih.2]; simpa using ceil_lem (b (k + 1) ^ 2) (b k) (b (k + 2)) hp h1 h2
  have hrec (m : ℕ) : (a (m + 6) : ℚ) = a m + a (m + 3) - a (m + 4) + 2 * a (m + 5) := by
    rw [(ha (m + 6)).1, (ha (m + 5)).1, (ha (m + 4)).1, (ha (m + 3)).1, (ha m).1]; exact_mod_cast b_rec m
  have ha0 : (a 0 : ℚ) = 6 := by exact_mod_cast (ha 0).1
  have ha1 : (a 1 : ℚ) = 11 := by exact_mod_cast (ha 1).1
  have ha2 : (a 2 : ℚ) = 20 := by exact_mod_cast (ha 2).1
  have ha3 : (a 3 : ℚ) = 36 := by exact_mod_cast (ha 3).1
  have ha4 : (a 4 : ℚ) = 65 := by exact_mod_cast (ha 4).1
  have ha5 : (a 5 : ℚ) = 117 := by exact_mod_cast (ha 5).1
  let F : ℚ⟦X⟧ := mk fun n => (a n : ℚ)
  have e : F * (-X ^ 6 - X ^ 3 + X ^ 2 - 2 * X + 1) =
      F - C (2 : ℚ) * (F * X ^ 1) + F * X ^ 2 - F * X ^ 3 - F * X ^ 6 := by rw [map_ofNat]; ring
  have e2 : (3 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 4 * X ^ 2 - X + 6 : ℚ⟦X⟧) =
      C 6 - X ^ 1 + C 4 * X ^ 2 + X ^ 3 + C 2 * X ^ 4 + C 3 * X ^ 5 := by
    rw [map_ofNat C 2, map_ofNat C 3, map_ofNat C 4, map_ofNat C 6]; ring
  change F * _ = _; rw [e, e2]; ext m
  simp only [F, map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C, coeff_X_pow]
  rcases Nat.lt_or_ge m 6 with hm | hm
  · interval_cases m <;> norm_num [ha0, ha1, ha2, ha3, ha4, ha5]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 6 := ⟨m - 6, by omega⟩
    simp (disch := omega) only [if_pos, if_neg]
    simp only [show k + 6 - 1 = k + 5 by omega, show k + 6 - 2 = k + 4 by omega,
      show k + 6 - 3 = k + 3 by omega, show k + 6 - 6 = k by omega, hrec k]; ring
