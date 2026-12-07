import OMAStatements.S_oeis_a255170
import Mathlib

namespace OMA.S_oeis_a255170
open Ordinal

def Tree.ch : Tree → List Tree | .leaf => [] | .cons h t => h :: t.ch
noncomputable def Tree.cd : Tree → Ordinal.{0} | .leaf => 0 | .cons h t => omega0 ^ h.cd + t.cd
def Tree.Gd : Tree → Prop | .leaf => True | .cons h t => h.Gd ∧ t.Gd ∧ ∀ c ∈ t.ch, c.cd ≤ h.cd
def Tree.St (t : Tree) := ∀ x ∈ t.ch, x = .leaf
def canAt k := {t : Tree | t.Gd ∧ t.weight = k}
def elig n := {t : Tree | t.Gd ∧ t.weight ≤ n ∧ (t.St → t.weight = n)}

lemma bel_om (t : Tree) o (h : ∀ c ∈ t.ch, c.cd < o) : t.cd < omega0 ^ o := by
  induction t with
  | leaf => exact opow_pos _ omega0_pos
  | cons a b _ ib =>
    exact isPrincipal_add_omega0_opow o ((opow_lt_opow_iff_right one_lt_omega0).2 (h a (by simp [Tree.ch])))
      (ib fun c hc => h c (by simp [Tree.ch, hc]))

lemma cons_pos (h t : Tree) : 0 < (Tree.cons h t).cd := lt_of_lt_of_le (opow_pos _ omega0_pos) le_self_add
lemma cd_zero {t : Tree} (eq : t.cd = 0) : t = .leaf := by cases t with | leaf => rfl | cons a b => exact absurd eq (cons_pos a b).ne'

lemma gd_inj {a b : Tree} (ha : a.Gd) (hb : b.Gd) (eq : a.cd = b.cd) : a = b := by
  have hm {h t k u : Tree} (g : (Tree.cons h t).Gd) (e : (Tree.cons h t).cd = (Tree.cons k u).cd) : k.cd ≤ h.cd := by
    by_contra! lt
    have sm := bel_om (.cons h t) k.cd fun c hc => (List.mem_cons.1 hc).elim (· ▸ lt) fun hc => (g.2.2 c hc).trans_lt lt
    rw [e] at sm; exact (not_lt_of_ge (le_self_add : omega0 ^ k.cd ≤ _ + u.cd)) sm
  induction a generalizing b with
  | leaf => exact (cd_zero eq.symm).symm
  | cons h t ih it =>
    cases b with
    | leaf => exact absurd eq (cons_pos h t).ne'
    | cons k u =>
      obtain rfl := ih ha.1 hb.1 (le_antisymm (hm hb eq.symm) (hm ha eq))
      rw [it ha.2.1 hb.2.1 (add_left_cancel eq)]

noncomputable def Expr.gr : Expr → Ordinal | .atom => 0 | .power l r => l.gr + omega0 ^ r.gr
lemma act_val (e : Expr) : e.value = omega0 ^ (omega0 ^ e.gr) := by
  induction e with | atom => simp [Expr.value, Expr.gr] | power a b ia ib => rw [Expr.value, ia, ib, ← opow_mul, ← opow_add]; rfl

noncomputable def Tree.grf : Tree → Tree → Tree
  | .leaf, r => .cons r .leaf
  | .cons h s, r => if h.cd < r.cd then .cons r .leaf else .cons h (s.grf r)

lemma grf_orig (l r : Tree) {x} (hm : x ∈ (l.grf r).ch) : x = r ∨ x ∈ l.ch := by
  induction l with
  | leaf => simpa [Tree.grf, Tree.ch] using hm
  | cons a b _ ib =>
    by_cases h : a.cd < r.cd
    · exact .inl (by simpa [Tree.grf, h, Tree.ch] using hm)
    · simp only [Tree.grf, if_neg h, Tree.ch, List.mem_cons] at hm ⊢
      exact hm.elim (fun e => .inr (.inl e)) fun hm => (ib hm).imp_right .inr

lemma grf_gd (l r : Tree) (gl : l.Gd) (gr : r.Gd) : (l.grf r).Gd := by
  have one : (Tree.cons r .leaf).Gd := ⟨gr, trivial, by simp [Tree.ch]⟩
  induction l with
  | leaf => exact one
  | cons a b _ ib =>
    by_cases h : a.cd < r.cd
    · simpa [Tree.grf, h] using one
    · rw [Tree.grf, if_neg h]
      exact ⟨gl.1, ib gl.2.1, fun x hx => (grf_orig b r hx).elim (· ▸ le_of_not_gt h) (gl.2.2 x)⟩

lemma grf_cd (l r : Tree) (gl : l.Gd) : (l.grf r).cd = l.cd + omega0 ^ r.cd := by
  induction l with
  | leaf => simp [Tree.grf, Tree.cd]
  | cons a b _ ib =>
    by_cases h : a.cd < r.cd
    · rw [Tree.grf, if_pos h, add_omega0_opow (bel_om (.cons a b) r.cd fun x hx =>
        (List.mem_cons.1 hx).elim (· ▸ h) fun hx => (gl.2.2 x hx).trans_lt h)]; simp [Tree.cd]
    · rw [Tree.grf, if_neg h, Tree.cd, ib gl.2.1, Tree.cd, add_assoc]

lemma wt_pos (t : Tree) : 0 < t.weight := by induction t with | leaf => decide | cons _ _ _ _ => simp [Tree.weight]; omega

lemma grf_wt (l r : Tree) : (l.grf r).weight ≤ l.weight + r.weight := by
  induction l with
  | leaf => simp [Tree.grf, Tree.weight, Nat.add_comm]
  | cons a b _ ib => by_cases h : a.cd < r.cd <;> [have := wt_pos a; skip] <;> simp [Tree.grf, h, Tree.weight] <;> omega

lemma grf_lf_wt (l : Tree) : (l.grf .leaf).weight = l.weight + 1 := by
  induction l with | leaf => rfl | cons a b _ ib => simp [Tree.grf, Tree.cd, Tree.weight, ib, Nat.add_assoc]

lemma grf_lf_st (l : Tree) (h : (l.grf .leaf).St) : l.St := by
  induction l with
  | leaf => simp [Tree.St, Tree.ch]
  | cons a b _ ib =>
    simp only [Tree.grf, Tree.cd, not_lt_zero, if_false] at h
    intro x hx; rcases List.mem_cons.1 hx with rfl | hx
    · exact h x (by simp [Tree.ch])
    · exact ib (fun y hy => h y (List.mem_cons_of_mem _ hy)) x hx

noncomputable def Expr.enc : Expr → Tree | .atom => .leaf | .power l r => l.enc.grf r.enc
lemma enc_gd (e : Expr) : e.enc.Gd := by induction e with | atom => trivial | power _ _ ia ib => exact grf_gd _ _ ia ib
lemma gr_cd (e : Expr) : e.gr = e.enc.cd := by induction e with | atom => rfl | power _ _ ia ib => simp [Expr.gr, Expr.enc, grf_cd _ _ (enc_gd _), ia, ib]
lemma enc_bd (e : Expr) : e.enc.weight ≤ e.leaves := by induction e with | atom => rfl | power _ _ ia ib => exact (grf_wt _ _).trans (Nat.add_le_add ia ib)

lemma enc_st (e : Expr) (h : e.enc.St) : e.enc.weight = e.leaves := by
  have ing (l r : Tree) : r ∈ (l.grf r).ch := by
    induction l with | leaf => simp [Tree.grf, Tree.ch] | cons a b _ ib => by_cases h : a.cd < r.cd <;> simp [Tree.grf, h, Tree.ch, ib]
  induction e with
  | atom => rfl
  | power a b ia ib =>
    have rb := h _ (ing a.enc b.enc)
    have bs : b.enc.St := by rw [rb]; simp [Tree.St, Tree.ch]
    change (a.enc.grf b.enc).St at h; rw [rb] at h
    have be := ib bs; rw [rb] at be
    change (a.enc.grf b.enc).weight = a.leaves + b.leaves
    rw [rb, grf_lf_wt, ia (grf_lf_st _ h), ← be]; rfl

def env : ℕ → Finset Tree | 0 => ∅ | n + 1 => insert .leaf ((env n ×ˢ env n).image fun p => .cons p.1 p.2)
lemma in_env n (t : Tree) (le : t.weight ≤ n) : t ∈ env n := by
  induction n generalizing t with
  | zero => have := wt_pos t; omega
  | succ n ih =>
    cases t with
    | leaf => simp [env]
    | cons a b =>
      simp only [Tree.weight] at le; have := wt_pos a; have := wt_pos b
      exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ih a (by omega), ih b (by omega)⟩, rfl⟩)

def bnd n := {t : Tree | t.Gd ∧ t.weight ≤ n}
lemma fin_bnd n : (bnd n).Finite := (env n).finite_toSet.subset fun t ht => in_env n t ht.2
lemma fin_at n : (canAt n).Finite := (fin_bnd n).subset fun _ ht => ⟨ht.1, ht.2.le⟩

lemma cnt_bnd n : (bnd n).ncard = ∑ i ∈ Finset.range n, (canAt (i + 1)).ncard := by
  induction n with
  | zero => rw [show bnd 0 = ∅ from Set.eq_empty_iff_forall_notMem.2 fun t ht => by have := ht.2; have := wt_pos t; omega]; simp
  | succ n ih =>
    have eq : bnd (n + 1) = bnd n ∪ canAt (n + 1) := Set.ext fun t =>
      ⟨fun ⟨g, h⟩ => if q : t.weight ≤ n then .inl ⟨g, q⟩ else .inr ⟨g, by omega⟩,
       fun h => h.elim (fun ⟨g, h⟩ => ⟨g, by omega⟩) fun ⟨g, h⟩ => ⟨g, by omega⟩⟩
    have dj : Disjoint (bnd n) (canAt (n + 1)) := Set.disjoint_left.2 fun _ ht hu => by have := ht.2; have := hu.2; omega
    rw [eq, Set.ncard_union_eq dj (fin_bnd n) (fin_at _), ih, Finset.sum_range_succ]

def sT : ℕ → Tree | 0 => .leaf | k + 1 => .cons .leaf (sT k)
lemma sT_wt k : (sT k).weight = k + 1 := by induction k with | zero => rfl | succ k ih => simp [sT, Tree.weight, ih, Nat.add_comm]
lemma sT_st k : (sT k).St := by induction k with | zero => simp [sT, Tree.St, Tree.ch] | succ k ih => simpa [sT, Tree.St, Tree.ch] using ih
lemma sT_gd k : (sT k).Gd := by induction k with | zero => trivial | succ k ih => exact ⟨trivial, ih, fun x hx => by rw [sT_st k x hx]⟩

lemma cnt_elig n (hn : 1 ≤ n) : (elig n).ncard + (n - 1) = ∑ i ∈ Finset.range n, (canAt (i + 1)).ncard := by
  have suniq (t : Tree) (h : t.St) : ∃ k, sT k = t := by
    induction t with
    | leaf => exact ⟨0, rfl⟩
    | cons a b _ ib =>
      obtain ⟨k, hk⟩ := ib fun x hx => h x (by simp [Tree.ch, hx])
      exact ⟨k + 1, by rw [sT, hk, h a (by simp [Tree.ch])]⟩
  let om := sT '' (↑(Finset.range (n - 1)) : Set ℕ)
  have sub : om ⊆ bnd n := by rintro _ ⟨k, hk, rfl⟩; have := Finset.mem_range.1 hk; exact ⟨sT_gd k, by rw [sT_wt]; omega⟩
  have eq : bnd n \ om = elig n := Set.ext fun t =>
    ⟨fun ⟨ht, no⟩ => ⟨ht.1, ht.2, fun h => by
        obtain ⟨k, rfl⟩ := suniq t h; have := ht.2; rw [sT_wt] at this ⊢
        by_contra ne; exact no ⟨k, Finset.mem_range.2 (by omega), rfl⟩⟩,
     fun ⟨g, le, hs⟩ => ⟨⟨g, le⟩, fun ⟨k, hk, e⟩ => by subst e; have := Finset.mem_range.1 hk; have := hs (sT_st k); rw [sT_wt] at this; omega⟩⟩
  have c := Set.ncard_sdiff_add_ncard_of_subset sub (fin_bnd n)
  rw [eq, cnt_bnd] at c
  have inj : Function.Injective sT := fun _ _ e => by simpa only [sT_wt, Nat.add_right_cancel_iff] using congrArg Tree.weight e
  simpa [om, Set.ncard_image_of_injective _ inj] using c

noncomputable def plc (a : Tree) : Tree → Tree
  | .leaf => .cons a .leaf
  | .cons b t => if a.cd < b.cd then .cons b (plc a t) else .cons a (.cons b t)

lemma plc_ch a t x : x ∈ (plc a t).ch ↔ x = a ∨ x ∈ t.ch := by
  induction t with | leaf => simp [plc, Tree.ch] | cons b t _ ih => by_cases p : a.cd < b.cd <;> simp [plc, p, Tree.ch, ih, or_left_comm]

lemma plc_gd {a t : Tree} (ga : a.Gd) (gt : t.Gd) : (plc a t).Gd := by
  induction t with
  | leaf => exact ⟨ga, trivial, by simp [Tree.ch]⟩
  | cons b t _ ih =>
    by_cases p : a.cd < b.cd
    · rw [plc, if_pos p]; exact ⟨gt.1, ih gt.2.1, fun c hc => ((plc_ch ..).1 hc).elim (· ▸ p.le) (gt.2.2 c)⟩
    · rw [plc, if_neg p]; exact ⟨ga, gt, fun c hc => (List.mem_cons.1 hc).elim (· ▸ le_of_not_gt p) fun h => (gt.2.2 c h).trans (le_of_not_gt p)⟩

lemma plc_same a t : SameShape (.cons a t) (plc a t) := by
  induction t with
  | leaf => exact .refl _
  | cons b t _ ih =>
    rw [plc]; split
    · exact .trans (.swap a b t) (.cons (.refl b) ih)
    · exact .refl _

lemma plc_comm {a b : Tree} (ga : a.Gd) (gb : b.Gd) (t : Tree) : plc a (plc b t) = plc b (plc a t) := by
  by_cases eq : a.cd = b.cd; · rw [gd_inj ga gb eq]
  induction t with
  | leaf => change (if a.cd < b.cd then _ else _) = (if b.cd < a.cd then _ else _); split_ifs <;> first | rfl | (exfalso; order)
  | cons x t _ ih =>
    by_cases ax : a.cd < x.cd <;> by_cases bx : b.cd < x.cd
    · simp only [plc, ax, bx, if_true, ih]
    · simp only [plc, ax, bx, ax.trans_le (le_of_not_gt bx), if_true, if_false]
    · simp only [plc, ax, bx, bx.trans_le (le_of_not_gt ax), if_true, if_false]
    · simp only [plc, ax, bx, if_false]; rcases lt_or_gt_of_ne eq with ab | ba
      · simp [ab, not_lt_of_gt ab]
      · simp [ba, not_lt_of_gt ba]

noncomputable def norm : Tree → Tree | .leaf => .leaf | .cons a t => plc (norm a) (norm t)
lemma norm_gd t : (norm t).Gd := by induction t with | leaf => trivial | cons _ _ ga gt => exact plc_gd ga gt
lemma norm_same t : SameShape t (norm t) := by induction t with | leaf => exact .refl _ | cons _ _ ia it => exact .trans (.cons ia it) (plc_same _ _)
lemma norm_inv {a b} (s : SameShape a b) : norm a = norm b := by
  induction s with
  | refl => rfl | symm _ ih => exact ih.symm | trans _ _ i j => exact i.trans j
  | cons _ _ i j => simp [norm, i, j] | swap a b t => exact plc_comm (norm_gd a) (norm_gd b) (norm t)
lemma norm_fix {t : Tree} (g : t.Gd) : norm t = t := by
  induction t with
  | leaf => rfl
  | cons a t ia it =>
    rw [norm, ia g.1, it g.2.1]; cases t with | leaf => rfl | cons b t => simp [plc, not_lt_of_ge (g.2.2 b (by simp [Tree.ch]))]

lemma cnt_shapes k : (shapeAt k).ncard = (canAt k).ncard := by
  have wt_inv {a b} (s : SameShape a b) : a.weight = b.weight := by
    induction s with | refl => rfl | symm _ ih => exact ih.symm | trans _ _ i j => exact i.trans j | cons _ _ i j => simp [Tree.weight, i, j] | swap => simp [Tree.weight]; omega
  let f : Tree → UnorderedTree := Quotient.mk shapeRelation
  have eq : f '' canAt k = shapeAt k := Set.ext fun u => Quotient.inductionOn u fun t =>
    ⟨fun ⟨_, ha, e⟩ => (congrArg UnorderedTree.weight e).symm.trans ha.2,
     fun h => ⟨norm t, ⟨norm_gd t, (wt_inv (norm_same t)).symm.trans h⟩, Quotient.sound (norm_same t).symm⟩⟩
  have inj : Set.InjOn f (canAt k) := fun a ha b hb e => by simpa only [norm_fix ha.1, norm_fix hb.1] using norm_inv (Quotient.exact e)
  rw [← eq, inj.ncard_image]

lemma app_ch (t : Tree) (acc : Expr) : ∃ out : Expr, out.leaves + 1 = acc.leaves + t.weight ∧ out.gr = acc.gr + t.cd := by
  induction t generalizing acc with
  | leaf => exact ⟨acc, rfl, (add_zero _).symm⟩
  | cons h s ih is =>
    obtain ⟨rt, lr, vr⟩ := ih .atom; change rt.leaves + 1 = 1 + h.weight at lr; change rt.gr = 0 + h.cd at vr; rw [zero_add] at vr
    obtain ⟨out, lo, vo⟩ := is (.power acc rt)
    change out.leaves + 1 = acc.leaves + rt.leaves + s.weight at lo; change out.gr = (acc.gr + omega0 ^ rt.gr) + s.cd at vo
    exact ⟨out, by change _ = acc.leaves + (h.weight + s.weight); omega, by rw [vo, vr, add_assoc, Tree.cd]⟩

lemma real_min (t : Tree) : ∃ e : Expr, e.leaves = t.weight ∧ e.gr = t.cd := by
  obtain ⟨e, l, g⟩ := app_ch t .atom; exact ⟨e, by change e.leaves + 1 = 1 + t.weight at l; omega, by simpa [Expr.gr] using g⟩

def pad : ℕ → Expr | 0 => .atom | k + 1 => .power (pad k) .atom
lemma pad_sp k : (pad k).leaves = k + 1 ∧ (pad k).gr = (k : Ordinal) := by
  induction k with | zero => simp [pad, Expr.leaves, Expr.gr] | succ k ih => simp [pad, Expr.leaves, Expr.gr, ih.1, ih.2]

lemma tower_cnt n (hn : 1 ≤ n) : (values n).ncard + (n - 1) = ∑ i ∈ Finset.range n, (shapeAt (i + 1)).ncard := by
  let pay (t : Tree) : Ordinal := omega0 ^ (omega0 ^ t.cd)
  have vim : values n = pay '' elig n := Set.ext fun v =>
    ⟨by rintro ⟨e, le, rfl⟩; exact ⟨e.enc, ⟨enc_gd e, le ▸ enc_bd e, fun h => (enc_st e h).trans le⟩, by rw [act_val, gr_cd]⟩,
     by rintro ⟨t, ⟨g, le, st⟩, rfl⟩
        suffices ∃ e : Expr, e.leaves = n ∧ e.gr = t.cd by obtain ⟨e, hl, hg⟩ := this; exact ⟨e, hl, by rw [act_val, hg]⟩
        by_cases eq : t.weight = n; · exact eq ▸ real_min t
        have ns : ¬ t.St := fun h => eq (st h)
        cases t with
        | leaf => exact (ns (by simp [Tree.St, Tree.ch])).elim
        | cons h s =>
          have pos : 0 < h.cd := by
            by_contra! hle; exact ns fun x hx => (List.mem_cons.1 hx).elim (· ▸ cd_zero (le_antisymm hle zero_le))
              fun hx => cd_zero (le_antisymm ((g.2.2 _ hx).trans hle) zero_le)
          let k := n - (Tree.cons h s).weight
          obtain ⟨r, lr, vr⟩ := real_min h; obtain ⟨lk, gk⟩ := pad_sp k
          have sm : (k : Ordinal) < omega0 ^ h.cd := (natCast_lt_omega0 k).trans_le (by simpa only [opow_one] using opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 pos))
          obtain ⟨out, lo, vo⟩ := app_ch s (.power (pad k) r)
          change out.leaves + 1 = (pad k).leaves + r.leaves + s.weight at lo; change out.gr = ((pad k).gr + omega0 ^ r.gr) + s.cd at vo
          exact ⟨out, by rw [lk, lr] at lo; dsimp [k, Tree.weight] at lo; change h.weight + s.weight ≤ n at le; omega, by rw [vo, gk, vr, add_omega0_opow sm]; rfl⟩⟩
  have dcnt : (values n).ncard = (elig n).ncard := vim ▸ Set.InjOn.ncard_image fun _ hx _ hy he =>
    gd_inj hx.1 hy.1 ((opow_right_inj one_lt_omega0).1 ((opow_right_inj one_lt_omega0).1 he))
  simpa only [dcnt, cnt_shapes] using cnt_elig n hn

end OMA.S_oeis_a255170

theorem OMA.solution : type_of% @OMA.S_oeis_a255170.main := OMA.S_oeis_a255170.tower_cnt
