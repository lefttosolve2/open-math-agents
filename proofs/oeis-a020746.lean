import OMAStatements.S_oeis_a020746

namespace P1A020746

def bt : ℕ → ℤ × ℤ × ℤ × ℤ × ℤ
  | 0 => (3, 7, 16, 36, 81)
  | n + 1 => ((bt n).2.1, (bt n).2.2.1, (bt n).2.2.2.1, (bt n).2.2.2.2,
      (bt n).1 + (bt n).2.2.1 + 2 * (bt n).2.2.2.2 + 1)

def b (n : ℕ) : ℤ := (bt n).1
lemma b_rec (n : ℕ) : b (n + 5) = b n + b (n + 2) + 2 * b (n + 4) + 1 := rfl
def U (n : ℕ) : ℤ := 3 * b n + 1
lemma U_rec (n : ℕ) : U (n + 5) = U n + U (n + 2) + 2 * U (n + 4) := by unfold U; rw [b_rec]; ring
def DU (n : ℕ) : ℤ := U (n + 1) ^ 2 - U n * U (n + 2)

lemma DU_rec (n : ℕ) : DU (n + 10) = -DU n + DU (n + 1) + 2 * DU (n + 2) - 4 * DU (n + 3) + 4 * DU (n + 4)
    + 6 * DU (n + 5) - 9 * DU (n + 6) - DU (n + 7) - 2 * DU (n + 8) := by
  have h12 : U (n + 12) = U (n + 7) + U (n + 9) + 2 * U (n + 11) := U_rec (n + 7)
  have h11 : U (n + 11) = U (n + 6) + U (n + 8) + 2 * U (n + 10) := U_rec (n + 6)
  have h10 : U (n + 10) = U (n + 5) + U (n + 7) + 2 * U (n + 9) := U_rec (n + 5)
  have h9 : U (n + 9) = U (n + 4) + U (n + 6) + 2 * U (n + 8) := U_rec (n + 4)
  have h8 : U (n + 8) = U (n + 3) + U (n + 5) + 2 * U (n + 7) := U_rec (n + 3)
  have h7 : U (n + 7) = U (n + 2) + U (n + 4) + 2 * U (n + 6) := U_rec (n + 2)
  have h6 : U (n + 6) = U (n + 1) + U (n + 3) + 2 * U (n + 5) := U_rec (n + 1)
  have h5 : U (n + 5) = U n + U (n + 2) + 2 * U (n + 4) := U_rec n
  simp only [DU, Nat.add_assoc]; rw [h12, h11, h10, h9, h8, h7, h6, h5]; ring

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
    let num := d * r - a * b; let q := num / p
    if p * q == num then (bRow p d a rs bs).map (q :: ·) else none
  | _, _ => none

def bSchur (p d : ℤ) : List ℤ → List (List ℤ) → Option (List (List ℤ))
  | [], [] => some []
  | a :: as, r :: rs =>
    match bRow p d a r (a :: as), bSchur p d as rs with
    | some r', some rs' => some (r' :: rs')
    | _, _ => none
  | _, _ => none

def bChol : ℕ → ℤ → List (List ℤ) → Bool
  | 0, _, [] => true
  | n + 1, p, (d :: u) :: rs =>
    decide (0 < d) && match bSchur p d u rs with | some M' => bChol n d M' | none => false
  | _, _, _ => false

lemma dot_map (c : ℤ) : ∀ u v, dot (u.map (c * ·)) v = c * dot u v
  | [], _ | _ :: _, [] => by simp [dot]
  | a :: as, x :: xs => by simp only [List.map_cons, dot, dot_map c as xs]; ring

lemma qf_scaleM (c : ℤ) : ∀ M v, qf (scaleM c M) v = c * qf M v
  | [], _ | _ :: _, [] | [] :: _, _ :: _ => by simp [scaleM, qf]
  | (d :: u) :: rs, x :: xs => by
    have ih := qf_scaleM c rs xs; simp only [scaleM, List.map_cons, qf, dot_map] at ih ⊢; rw [ih]; ring

lemma dot_zipAdd : ∀ a b v, a.length = b.length → dot (List.zipWith (· + ·) a b) v = dot a v + dot b v
  | [], [], _, _ | _ :: _, _ :: _, [], _ => by simp [dot]
  | a :: as, b :: bs, x :: xs, h => by simp only [List.zipWith_cons_cons, dot, dot_zipAdd as bs xs (by simpa using h)]; ring
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

lemma qf_addM : ∀ n A B v, tri n A = true → tri n B = true → qf (addM A B) v = qf A v + qf B v
  | 0, [], [], _, _, _ => by simp [addM, qf]
  | n + 1, (da :: ua) :: ra, (db :: ub) :: rb, x :: xs, ha, hb => by
    simp only [tri, Bool.and_eq_true, decide_eq_true_eq, List.length_cons, Nat.succ.injEq] at ha hb
    simp only [addM, List.zipWith_cons_cons, qf, dot_zipAdd ua ub xs (ha.1.trans hb.1.symm), qf_addM n ra rb xs ha.2 hb.2]; ring
  | _ + 1, _ :: _, _ :: _, [], _, _ => by simp [addM, qf]
  | 0, _, _ :: _, _, _, hb | _ + 1, _, [], _, _, hb | _ + 1, _, [] :: _, _, _, hb => by simp [tri] at hb
  | 0, _ :: _, _, _, ha, _ | _ + 1, [], _, _, ha, _ | _ + 1, [] :: _, _, _, ha, _ => by simp [tri] at ha

lemma dot_zipSym (a b : ℤ) : ∀ as bs v, as.length = bs.length →
    dot (List.zipWith (fun x y => a * y + b * x) as bs) v = a * dot bs v + b * dot as v
  | [], [], _, _ | _ :: _, _ :: _, [], _ => by simp [dot]
  | x :: xs, y :: ys, z :: zs, h => by simp only [List.zipWith_cons_cons, dot, dot_zipSym a b xs ys zs (by simpa using h)]; ring
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

lemma qf_symProd : ∀ a b v, a.length = b.length → qf (symProd a b) v = 2 * dot a v * dot b v
  | [], [], _, _ | _ :: _, _ :: _, [], _ => by simp [symProd, qf, dot]
  | a :: as, b :: bs, x :: xs, h => by
    simp only [symProd, qf, dot, dot_zipSym a b as bs xs (by simpa using h), qf_symProd as bs xs (by simpa using h)]; ring
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

lemma qf_rank1 (c : ℤ) : ∀ a v, qf (rank1 c a) v = c * (dot a v) ^ 2
  | [], _ | _ :: _, [] => by simp [rank1, qf, dot]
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
    have hsp : splitLast ((d :: u) :: rs) = ((d :: u).dropLast :: (splitLast rs).1, (d :: u).getLastD 0 :: (splitLast rs).2.1, (splitLast rs).2.2) := by
      cases rs with | nil => simp [tri] at hM | cons _ _ => simp [splitLast]
    have hdl : (d :: u).dropLast = d :: u.dropLast := List.dropLast_cons_of_ne_nil (by cases u with | nil => simp at hM | cons _ _ => exact List.cons_ne_nil _ _)
    have hgl : (d :: u).getLastD 0 = u.getLastD 0 := by cases u with | nil => simp at hM | cons _ _ => rfl
    have ih := qf_snoc z n rs ys hM.2 (by simpa using hys)
    have hds := dot_snoc z u ys (by simp at hys; omega)
    rw [hsp, hdl, hgl]; simp only [List.cons_append, qf, dot, hds, ih]; ring
  | 0, [], _, hM, _ | 0, [] :: _, _, hM, _ | 0, (_ :: _ :: _) :: _, _, hM, _ | 0, _ :: _ :: _, _, hM, _
  | _ + 1, [], _, hM, _ | _ + 1, [] :: _, _, hM, _ => by simp [tri] at hM
  | 0, _, _ :: _, _, hys | _ + 1, _, [], _, hys => by simp at hys

lemma bRow_spec (p d a : ℤ) : ∀ r b r', bRow p d a r b = some r' →
    r'.length = r.length ∧ ∀ v, p * dot r' v = d * dot r v - a * dot b v
  | [], [], r', h => by simp [bRow] at h; subst h; simp [dot]
  | r :: rs, b :: bs, r', h => by
    simp only [bRow] at h; split_ifs at h with hq; simp only [Option.map_eq_some_iff] at h
    obtain ⟨rt, hrt, rfl⟩ := h; obtain ⟨hl, hd⟩ := bRow_spec p d a rs bs rt hrt
    simp only [beq_iff_eq] at hq
    refine ⟨by simp [hl], fun v => ?_⟩
    cases v with | nil => simp [dot] | cons x xs => simp only [dot]; have := hd xs; linear_combination x * hq + this
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [bRow] at h

lemma bSchur_spec (p d : ℤ) : ∀ n u rs M', tri n rs = true → bSchur p d u rs = some M' →
    tri n M' = true ∧ ∀ v, p * qf M' v = d * qf rs v - (dot u v) ^ 2
  | 0, [], [], M', _, h => by simp [bSchur] at h; subst h; exact ⟨rfl, fun v => by cases v <;> simp [qf, dot]⟩
  | n + 1, a :: as, (r0 :: rt) :: rs, M', ht, h => by
    simp only [tri, Bool.and_eq_true, decide_eq_true_eq, List.length_cons, Nat.succ.injEq] at ht
    cases hr' : bRow p d a (r0 :: rt) (a :: as) with
    | none => simp [bSchur, hr'] at h
    | some r' =>
      cases hrs' : bSchur p d as rs with
      | none => simp [bSchur, hr', hrs'] at h
      | some rs' =>
        simp only [bSchur, hr', hrs', Option.some.injEq] at h; subst h
        simp only [bRow] at hr'; split_ifs at hr' with hq0; simp only [Option.map_eq_some_iff] at hr'
        obtain ⟨qt, hqt, rfl⟩ := hr'; simp only [beq_iff_eq] at hq0
        obtain ⟨hl, hdot⟩ := bRow_spec p d a rt as qt hqt
        obtain ⟨ht', hqf⟩ := bSchur_spec p d n as rs rs' ht.2 hrs'
        refine ⟨by simp [tri, hl, ht.1, ht'], fun v => ?_⟩
        cases v with | nil => simp [qf, dot] | cons x xs =>
          simp only [qf, dot]; have h1 := hdot xs; have h2 := hqf xs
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
    | some M' =>
      simp only [hm] at hc
      obtain ⟨ht', hqf⟩ := bSchur_spec p d n u rs M' ht.2 hm
      have ih := bChol_nonneg n d M' hc.1 ht' hc.2
      cases v with | nil => simp [qf] | cons x xs =>
        have h1 := ih xs; have h2 := hqf xs
        have hmul : 0 ≤ d * qf ((d :: u) :: rs) (x :: xs) := by
          simp only [qf]; nlinarith [sq_nonneg (d * x + dot u xs), mul_nonneg hp.le h1]
        exact nonneg_of_mul_nonneg_right hmul hc.1
  | 0, _, _ :: _, _, ht, _, _ | _ + 1, _, [], _, ht, _, _ | _ + 1, _, [] :: _, _, ht, _, _ => by simp [tri] at ht

def Mv : List (List ℤ) := [
  [19648,9314,-23986,42063,-15874,-137359,-33820,-31175,-8612,-12772],
  [6354,-12624,19558,-4193,-71809,-16796,-16419,-4105,-6715],
  [31879,-51589,15406,173438,41782,39409,10435,16192],
  [93828,-34301,-296177,-73024,-67112,-18662,-27592],
  [26635,96477,26935,21698,7439,8762],
  [1000000,241955,227441,60906,93165],
  [59369,54977,15072,22501],
  [51761,13828,21192],
  [3860,5656],
  [8686]
]

def cv : List ℤ := [-1, 1, 2, -4, 4, 6, -9, -1, -2, 0]
def shiftM : List (List ℤ) :=
  let p := splitLast Mv
  addM (addM (List.replicate 10 0 :: p.1) (symProd cv (0 :: p.2.1))) (rank1 p.2.2 cv)
def Ml : List (List ℤ) := addM (scaleM 4 Mv) (scaleM (-1) shiftM)
def Md : List (List ℤ) :=
  match scaleM 757 Mv with | (d :: u) :: rs => ((d - 200000) :: u) :: rs | _ => []

set_option maxRecDepth 200000 in
lemma hMl : bChol 10 1 Ml = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma hMd : bChol 10 1 Md = true := by decide +kernel
lemma htriV : tri 10 Mv = true := by decide
lemma htriL : tri 10 Ml = true := by decide
lemma htriD : tri 10 Md = true := by decide
lemma htriP : tri 10 (List.replicate 10 0 :: (splitLast Mv).1) = true := by decide
lemma htriSym : tri 10 (symProd cv (0 :: (splitLast Mv).2.1)) = true := by decide
lemma htriR : tri 10 (rank1 (splitLast Mv).2.2 cv) = true := by decide
lemma htriAdd : tri 10 (addM (List.replicate 10 0 :: (splitLast Mv).1) (symProd cv (0 :: (splitLast Mv).2.1))) = true := by decide
lemma htri4 : tri 10 (scaleM 4 Mv) = true := by decide
lemma htriS : tri 10 (scaleM (-1) shiftM) = true := by decide

lemma lyap (y0 : ℤ) (ys : List ℤ) (hys : ys.length = 9) :
    qf Mv (ys ++ [dot cv (y0 :: ys)]) ≤ 4 * qf Mv (y0 :: ys) := by
  have h := bChol_nonneg 10 1 Ml (by decide) htriL hMl (y0 :: ys)
  rw [Ml, qf_addM 10 _ _ _ htri4 htriS, qf_scaleM, qf_scaleM, shiftM,
    qf_addM 10 _ _ _ htriAdd htriR, qf_addM 10 _ _ _ htriP htriSym,
    qf_symProd _ _ _ (by decide), qf_rank1] at h
  rw [qf_snoc (dot cv (y0 :: ys)) 9 Mv ys htriV hys]
  have h0 : qf (List.replicate 10 0 :: (splitLast Mv).1) (y0 :: ys) = qf (splitLast Mv).1 ys := by
    have : dot (List.replicate 9 (0 : ℤ)) ys = 0 := by
      clear h hys; generalize (9 : ℕ) = k; induction k generalizing ys with
      | zero => simp [dot]
      | succ k ih => cases ys with | nil => simp [dot] | cons a as => simp [List.replicate_succ, dot, ih]
    rw [List.replicate_succ, qf, this]; ring
  have hw : dot (0 :: (splitLast Mv).2.1) (y0 :: ys) = dot (splitLast Mv).2.1 ys := by simp [dot]
  rw [h0, hw] at h; linarith

lemma dbound (y0 : ℤ) (ys : List ℤ) : 200000 * y0 ^ 2 ≤ 757 * qf Mv (y0 :: ys) := by
  have h := bChol_nonneg 10 1 Md (by decide) htriD hMd (y0 :: ys)
  have h1 := qf_scaleM 757 Mv (y0 :: ys)
  have h2 : qf Md (y0 :: ys) = qf (scaleM 757 Mv) (y0 :: ys) - 200000 * y0 ^ 2 := by
    simp only [Md, scaleM, Mv, List.map_cons, qf]; ring
  linarith

def Dv (n : ℕ) : List ℤ := (List.range 10).map (fun i => DU (n + i))

lemma Dv_succ (n : ℕ) : Dv (n + 1) = (Dv n).tail ++ [dot cv (Dv n)] := by
  have h : dot cv (Dv n) = DU (n + 10) := by
    rw [DU_rec n]; simp [cv, Dv, List.range_succ_eq_map, dot]; ring
  rw [h]; simp [Dv, List.range_succ_eq_map, Nat.add_left_comm, Nat.add_comm]

set_option maxRecDepth 20000 in
lemma early : ∀ n < 30, 0 < b n ∧ 0 ≤ b (n + 1) ^ 2 - b n * b (n + 2) ∧ b (n + 1) ^ 2 - b n * b (n + 2) < b n := by decide

set_option maxRecDepth 20000 in
lemma base30 : 4 ≤ U 30 ∧ 44 * U 30 + 5 ≤ 20 * U 31 ∧ 20 * U 31 ≤ 46 * U 30 - 5 ∧
    10 * qf Mv (Dv 30) ≤ 237 * U 30 ^ 2 := by decide +kernel

lemma invar (n : ℕ) (hn : 30 ≤ n) : 4 ≤ U n ∧ 44 * U n + 5 ≤ 20 * U (n + 1) ∧
    20 * U (n + 1) ≤ 46 * U n - 5 ∧ 10 * qf Mv (Dv n) ≤ 237 * U n ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => exact base30
  | succ k _ ih =>
    obtain ⟨hU, hlo, hhi, hV⟩ := ih
    have hd := dbound (DU k) (Dv k).tail
    have hD : Dv k = DU k :: (Dv k).tail := rfl
    rw [← hD] at hd
    have hsq : (10 * DU k) ^ 2 ≤ (3 * U k) ^ 2 := by nlinarith [sq_nonneg (U k)]
    have hw1 : -3 * U k ≤ 10 * DU k := by nlinarith
    have hw2 : 10 * DU k ≤ 3 * U k := by nlinarith
    have hp1 : 0 < U (k + 1) := by linarith
    have eD : DU k = U (k + 1) ^ 2 - U k * U (k + 2) := rfl
    have hk1 : 0 ≤ 20 * U k * (20 * U (k + 2) - (44 * U (k + 1) + 5)) := by
      have : 20 * U k * (20 * U (k + 2) - (44 * U (k + 1) + 5)) =
          (20 * U (k + 1) - 44 * U k - 5) * (20 * U (k + 1)) + 5 * (20 * U (k + 1) - 20 * U k) - 400 * DU k := by rw [eD]; ring
      nlinarith [mul_nonneg (show 0 ≤ 20 * U (k + 1) - 44 * U k - 5 by linarith) hp1.le]
    have hk2 : 0 ≤ 20 * U k * (46 * U (k + 1) - 5 - 20 * U (k + 2)) := by
      have : 20 * U k * (46 * U (k + 1) - 5 - 20 * U (k + 2)) =
          (46 * U k - 5 - 20 * U (k + 1)) * (20 * U (k + 1)) + 5 * (20 * U (k + 1) - 20 * U k) + 400 * DU k := by rw [eD]; ring
      nlinarith [mul_nonneg (show 0 ≤ 46 * U k - 5 - 20 * U (k + 1) by linarith) hp1.le]
    have hL := lyap (DU k) (Dv k).tail (by simp [Dv])
    rw [← hD, ← Dv_succ k] at hL
    exact ⟨by linarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma window (n : ℕ) : 0 < b n ∧ 0 ≤ b (n + 1) ^ 2 - b n * b (n + 2) ∧ b (n + 1) ^ 2 - b n * b (n + 2) < b n := by
  rcases Nat.lt_or_ge n 30 with hn | hn
  · exact early n hn
  · obtain ⟨hU, hlo, hhi, hV⟩ := invar n hn
    obtain ⟨-, hlo1, hhi1, -⟩ := invar (n + 1) (by omega)
    have hd := dbound (DU n) (Dv n).tail
    have hD : Dv n = DU n :: (Dv n).tail := rfl
    rw [← hD] at hd
    have hsq : (10 * DU n) ^ 2 ≤ (3 * U n) ^ 2 := by nlinarith [sq_nonneg (U n)]
    have hw1 : -3 * U n ≤ 10 * DU n := by nlinarith
    have hw2 : 10 * DU n ≤ 3 * U n := by nlinarith
    have e9 : 9 * (b (n + 1) ^ 2 - b n * b (n + 2)) = DU n + U (n + 2) - 2 * U (n + 1) + U n := by unfold DU U; ring
    have eb : 3 * b n = U n - 1 := by unfold U; ring
    exact ⟨by linarith, by linarith, by linarith⟩

lemma floor_lem (x y m : ℤ) (hy : 0 < y) (h1 : 0 ≤ x - y * m) (h2 : x - y * m < y) :
    ⌊(x : ℚ) / (y : ℚ)⌋ = m := by
  have hy' : (0 : ℚ) < y := by exact_mod_cast hy
  have h1' : (0 : ℚ) ≤ (x : ℚ) - (y : ℚ) * (m : ℚ) := by exact_mod_cast h1
  have h2' : (x : ℚ) - (y : ℚ) * (m : ℚ) < (y : ℚ) := by exact_mod_cast h2
  rw [Int.floor_eq_iff, le_div_iff₀ hy', div_lt_iff₀ hy']; exact ⟨by linarith, by linarith⟩

lemma b_hom (n : ℕ) : b (n + 6) = -b n + b (n + 1) - b (n + 2) + b (n + 3) - 2 * b (n + 4) + 3 * b (n + 5) := by
  have h1 := b_rec n; have h2 := b_rec (n + 1); linarith

end P1A020746

open OMA.S_oeis_a020746 P1A020746 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a020746.main := by
  have ha : ∀ n, a n = b n ∧ a (n + 1) = b (n + 1) := fun n => by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨hp, h1, h2⟩ := window k
      show ⌊((a (k + 1) : ℚ) ^ 2 / (a k : ℚ))⌋ = b (k + 2)
      rw [ih.1, ih.2]; simpa using floor_lem (b (k + 1) ^ 2) (b k) (b (k + 2)) hp h1 h2
  have hrec (m : ℕ) : (a (m + 6) : ℚ) = -a m + a (m + 1) - a (m + 2) + a (m + 3) - 2 * a (m + 4) + 3 * a (m + 5) := by
    rw [(ha (m + 6)).1, (ha (m + 5)).1, (ha (m + 4)).1, (ha (m + 3)).1, (ha (m + 2)).1, (ha (m + 1)).1, (ha m).1]
    exact_mod_cast b_hom m
  have ha0 : (a 0 : ℚ) = 3 := by exact_mod_cast (ha 0).1
  have ha1 : (a 1 : ℚ) = 7 := by exact_mod_cast (ha 1).1
  have ha2 : (a 2 : ℚ) = 16 := by exact_mod_cast (ha 2).1
  have ha3 : (a 3 : ℚ) = 36 := by exact_mod_cast (ha 3).1
  have ha4 : (a 4 : ℚ) = 81 := by exact_mod_cast (ha 4).1
  have ha5 : (a 5 : ℚ) = 182 := by exact_mod_cast (ha 5).1
  let F : ℚ⟦X⟧ := mk fun n => (a n : ℚ)
  have e : F * ((1 - X) * (1 - 2 * X - X ^ 3 - X ^ 5)) =
      F - C (3 : ℚ) * (F * X ^ 1) + C (2 : ℚ) * (F * X ^ 2) - F * X ^ 3 + F * X ^ 4 - F * X ^ 5 + F * X ^ 6 := by
    rw [map_ofNat C 2, map_ofNat C 3]; ring
  have e2 : (-X ^ 5 + X ^ 4 - X ^ 3 + X ^ 2 - 2 * X + 3 : ℚ⟦X⟧) =
      C 3 - C 2 * X ^ 1 + X ^ 2 - X ^ 3 + X ^ 4 - X ^ 5 := by
    rw [map_ofNat C 2, map_ofNat C 3]; ring
  change F * _ = _; rw [e, e2]; ext m
  simp only [F, map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C, coeff_X_pow]
  rcases Nat.lt_or_ge m 6 with hm | hm
  · interval_cases m <;> norm_num [ha0, ha1, ha2, ha3, ha4, ha5]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 6 := ⟨m - 6, by omega⟩
    simp (disch := omega) only [if_pos, if_neg]
    simp only [show k + 6 - 1 = k + 5 by omega, show k + 6 - 2 = k + 4 by omega,
      show k + 6 - 3 = k + 3 by omega, show k + 6 - 4 = k + 2 by omega,
      show k + 6 - 5 = k + 1 by omega, show k + 6 - 6 = k by omega, hrec k]; ring
