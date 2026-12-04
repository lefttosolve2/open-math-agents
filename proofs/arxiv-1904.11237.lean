import OMAStatements.S_arxiv_1904_11237
import Mathlib
namespace OMA.X_arxiv_1904_11237
open FreeGroup

abbrev Ltr := Bool × Bool

def la : Ltr := (false, true)
def lb : Ltr := (true, true)
def la' : Ltr := (false, false)
def lb' : Ltr := (true, false)

def w (x y : Ltr) : ℤ :=
  if x = la ∧ y = lb then 1 else if x = lb' ∧ y = la' then -1 else
  if x = lb ∧ y = la then -1 else if x = la' ∧ y = lb' then 1 else 0

theorem w_swap : ∀ x y : Ltr, w y x = -w x y := by decide
theorem w_inv : ∀ x y : Ltr, w (x.1, !x.2) (y.1, !y.2) = w x y := by decide
theorem w_bd : ∀ x y : Ltr, |w x y| ≤ 1 := by decide

def φ : List Ltr → ℤ
  | x :: y :: t => w x y + φ (y :: t)
  | _ => 0

def jn (l1 l2 : List Ltr) : ℤ :=
  match l1.getLast?, l2.head? with
  | some x, some y => w x y
  | _, _ => 0

theorem jn_bd (l1 l2 : List Ltr) : |jn l1 l2| ≤ 1 := by
  unfold jn
  split
  · exact w_bd _ _
  · simp

theorem φ_append : ∀ l1 l2 : List Ltr, φ (l1 ++ l2) = φ l1 + φ l2 + jn l1 l2
  | [], l2 => by simp [φ, jn]
  | [x], [] => by simp [φ, jn]
  | [x], y :: l2 => by simp [φ, jn]; ring
  | x :: y :: t, l2 => by
      have ih := φ_append (y :: t) l2
      simp only [List.cons_append] at ih ⊢
      rw [φ, ih, φ]
      have : jn (x :: y :: t) l2 = jn (y :: t) l2 := by
        unfold jn; rw [List.getLast?_cons_cons]
      rw [this]; ring

theorem φ_cons (x : Ltr) (t : List Ltr) :
    φ (x :: t) = (match t.head? with | some y => w x y | none => 0) + φ t := by
  cases t with
  | nil => simp [φ]
  | cons y t => simp [φ]

theorem φ_reverse : ∀ l : List Ltr, φ l.reverse = -φ l
  | [] => by simp [φ]
  | x :: t => by
      rw [List.reverse_cons, φ_append, φ_reverse t, φ_cons]
      unfold jn
      rw [List.getLast?_reverse]
      cases t with
      | nil => simp [φ]
      | cons y t => simp [φ, w_swap y x]

theorem φ_map : ∀ l : List Ltr, φ (l.map fun x => (x.1, !x.2)) = φ l
  | [] => by simp [φ]
  | [x] => by simp [φ]
  | x :: y :: t => by
      have ih := φ_map (y :: t)
      simp only [List.map_cons] at ih ⊢
      rw [φ, ih, φ, w_inv]

theorem φ_invRev (l : List Ltr) : φ (invRev l) = -φ l := by
  unfold invRev
  rw [φ_reverse, φ_map]

theorem decomp : ∀ (L1 L2 : List Ltr), FreeGroup.IsReduced L1 → FreeGroup.IsReduced L2 →
    ∃ u c v, L1 = u ++ c ∧ L2 = invRev c ++ v ∧ reduce (L1 ++ L2) = u ++ v := by
  intro L1
  induction L1 using List.reverseRecOn with
  | nil =>
    intro L2 _ h2
    exact ⟨[], [], L2, rfl, by simp [invRev], by simpa using h2.reduce_eq⟩
  | append_singleton L1' x ih =>
    intro L2 h1 h2
    cases L2 with
    | nil => exact ⟨L1' ++ [x], [], [], by simp, by simp [invRev], by simpa using h1.reduce_eq⟩
    | cons y L2' =>
      by_cases hy : y = (x.1, !x.2)
      · subst hy
        have h1' : FreeGroup.IsReduced L1' := by
          unfold FreeGroup.IsReduced at h1 ⊢; exact (List.isChain_append.mp h1).1
        have h2' : FreeGroup.IsReduced L2' := by
          unfold FreeGroup.IsReduced at h2 ⊢
          exact (List.isChain_append.mp (show List.IsChain _ ([(x.1, !x.2)] ++ L2') from h2)).2.1
        obtain ⟨u, c, v, e1, e2, e3⟩ := ih L2' h1' h2'
        refine ⟨u, c ++ [x], v, by rw [e1, List.append_assoc], ?_, ?_⟩
        · rw [invRev_append, e2]; simp [invRev]
        · have hs : Red.Step (L1' ++ [x] ++ (x.1, !x.2) :: L2') (L1' ++ L2') := by
            have := @Red.Step.not _ L1' L2' x.1 x.2
            simpa using this
          rw [reduce.Step.eq hs, e3]
      · have hred : FreeGroup.IsReduced (L1' ++ [x] ++ y :: L2') := by
          unfold FreeGroup.IsReduced
          rw [List.isChain_append]
          refine ⟨h1, h2, ?_⟩
          intro a ha b hb
          simp at ha hb
          subst ha; subst hb
          intro h12
          rcases x with ⟨x1, x2⟩
          rcases y with ⟨y1, y2⟩
          simp only at h12 ⊢
          subst h12
          by_contra hne
          apply hy
          cases x2 <;> cases y2 <;> simp_all
        exact ⟨L1' ++ [x], [], y :: L2', by simp, by simp [invRev], hred.reduce_eq⟩

theorem quasi (g h : FreeGroup Bool) :
    |φ (g * h).toWord - φ g.toWord - φ h.toWord| ≤ 3 := by
  rw [toWord_mul]
  obtain ⟨u, c, v, e1, e2, e3⟩ := decomp _ _ (isReduced_toWord (x := g)) (isReduced_toWord (x := h))
  rw [e3, e1, e2, φ_append, φ_append, φ_append, φ_invRev]
  have h1 := jn_bd u v
  have h2 := jn_bd u c
  have h3 := jn_bd (invRev c) v
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

theorem pal_zero (g : FreeGroup Bool) (hg : OMA.S_arxiv_1904_11237.IsPalindrome g) :
    φ g.toWord = 0 := by
  have h := φ_reverse g.toWord
  unfold OMA.S_arxiv_1904_11237.IsPalindrome at hg
  rw [hg] at h
  linarith

theorem prod_bd : ∀ xs : List (FreeGroup Bool),
    (∀ p ∈ xs, OMA.S_arxiv_1904_11237.IsPalindrome p) → |φ xs.prod.toWord| ≤ 3 * xs.length
  | [], _ => by simp [φ]
  | p :: ps, h => by
      have ih := prod_bd ps (fun q hq => h q (List.mem_cons_of_mem _ hq))
      have hp := pal_zero p (h p List.mem_cons_self)
      have hq := quasi p ps.prod
      rw [List.prod_cons]
      rw [hp] at hq
      simp only [List.length_cons]
      rw [abs_le] at ih hq ⊢
      push_cast
      constructor <;> linarith [ih.1, ih.2, hq.1, hq.2]

def blk : List Ltr := [la, lb, la', lb']

def LN (n : ℕ) : List Ltr := (List.replicate n blk).flatten

theorem LN_succ (n : ℕ) : LN (n + 1) = blk ++ LN n := by
  simp [LN, List.replicate_succ]

theorem LN_red : ∀ n, FreeGroup.IsReduced (LN n)
  | 0 => by simp [LN, FreeGroup.IsReduced.nil]
  | n + 1 => by
      rw [LN_succ]
      unfold FreeGroup.IsReduced
      rw [List.isChain_append]
      refine ⟨by simp [blk, la, lb, la', lb', List.isChain_cons_cons], LN_red n, ?_⟩
      intro x hx y hy
      cases n with
      | zero => simp [LN] at hy
      | succ m =>
        rw [LN_succ] at hy
        simp [blk, la, lb, la', lb'] at hx hy
        subst hx; subst hy
        simp

theorem φ_LN : ∀ n, φ (LN n) = 2 * n
  | 0 => by simp [LN, φ]
  | n + 1 => by
      rw [LN_succ, φ_append, φ_LN n]
      have hb : φ blk = 2 := by decide
      rw [hb]
      cases n with
      | zero => simp [jn, LN]
      | succ m =>
        have : jn blk (LN (m + 1)) = 0 := by
          rw [LN_succ]; simp [jn, blk, w, la, lb, la', lb']
        rw [this]; push_cast; ring

end OMA.X_arxiv_1904_11237

open FreeGroup OMA.X_arxiv_1904_11237 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1904_11237.main) := by
  rintro ⟨R, hR⟩
  obtain ⟨xs, hprod, hgeo, hlen⟩ := hR (mk (LN (2 * R + 1)), 1)
  have key : ∀ ys : List OMA.S_arxiv_1904_11237.Lattice, (ys.map Prod.fst).prod = ys.prod.1 := by
    intro ys
    induction ys with
    | nil => rfl
    | cons a t ih => simp [List.prod_cons, ih]
  have h1 : (xs.map Prod.fst).prod = mk (LN (2 * R + 1)) := by
    rw [key, hprod]
  have hpal : ∀ p ∈ xs.map Prod.fst, OMA.S_arxiv_1904_11237.IsPalindrome p := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (hgeo q hq).1
  have hb := prod_bd _ hpal
  rw [h1, toWord_mk, (LN_red _).reduce_eq, φ_LN, List.length_map] at hb
  rw [abs_le] at hb
  have : (xs.length : ℤ) ≤ R := by exact_mod_cast hlen
  push_cast at hb
  linarith [hb.2]
