import OMAStatements.S_arxiv_1904_11237
import Mathlib

open OMA.S_arxiv_1904_11237 FreeGroup

private abbrev L := Bool × Bool

private def w (a b : L) : ℤ := if a.1 = b.1 then 0 else if (a.1 == (a.2 == b.2)) then 1 else -1

private def sc : List L → ℤ
  | a :: b :: l => w a b + sc (b :: l)
  | _ => 0

private lemma anti (a b : L) : w a b = - w b a := by revert a b; decide

private lemma small (a b : L) : |w a b| ≤ 1 := by revert a b; decide

private lemma snoc (l : List L) (a b : L) : sc (l ++ [a,b]) = sc (l ++ [a]) + w a b := by
  induction l with
  | nil => simp [sc]
  | cons c l ih => cases l <;> simp_all [sc, add_assoc]

private def word : ℕ → List L
| 0 => [(false,false)]
| n+1 => [(false,false),(true,true),(false,true),(true,false)] ++ word n

private lemma join (l r : List L) : |sc (l ++ r) - sc l - sc r| ≤ 1 := by
  induction l with
  | nil => simp [sc]
  | cons a l ih =>
    cases l with
    | nil => cases r with
             | nil => decide +revert
             | cons b r => simpa [sc] using small a b
    | cons b l => simpa [sc, add_sub_add_left_eq_sub] using ih

private lemma revsc (l : List L) : sc l.reverse = -sc l := by
  induction l with
  | nil => simp [sc]
  | cons a l ih => cases l with
                   | nil => simp [sc]
                   | cons b l => simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at *; rw [snoc,ih,anti b a]; simp [sc]

private lemma decomp (l r : List (Bool × Bool)) (hl : IsReduced l) (hr : IsReduced r) : ∃ u v t : List (Bool × Bool), l = u ++ t ∧ r = invRev t ++ v ∧ reduce (l ++ r) = u ++ v := by
  induction l using List.reverseRecOn generalizing r with
  | nil => exact ⟨[],r,[],rfl,rfl,by simpa using hr.reduce_eq⟩
  | append_singleton l a ih =>
    cases r with
    | nil => exact ⟨l ++ [a],[],[],by simp,rfl,by simpa using hl.reduce_eq⟩
    | cons b r =>
      by_cases h : a.1 = b.1 ∧ a.2 = !b.2
      · have hr' : IsReduced r := List.IsChain.tail hr
        have hl' : IsReduced l := (List.isChain_append.mp hl).1
        obtain ⟨u,v,t,hu,hv,ht⟩ := ih r hl' hr'
        refine ⟨u,v,t ++ [a],by simp [hu],?_,?_⟩
        · have hab : (a.1,!a.2) = b := Prod.ext h.1 (by simp [h.2]); simpa [invRev,List.map_append,List.reverse_append,hab] using congrArg (List.cons b) hv
        · rw [← ht]; apply reduce.Step.eq; obtain ⟨x,p⟩ := a; obtain ⟨y,q⟩ := b; simp at h; obtain ⟨rfl,rfl⟩ := h; simpa using (Red.Step.not l r x (!q))
      · refine ⟨l ++ [a], b :: r, [], by simp,rfl,?_⟩
        apply IsReduced.reduce_eq
        apply List.isChain_append.mpr
        refine ⟨hl,hr,?_⟩
        have key : a.1 = b.1 → a.2 = b.2 := by cases ha : a.2 <;> cases hb : b.2 <;> simp_all
        simpa using key

private lemma fw (a b : L) : w (a.1,!a.2) (b.1,!b.2) = w a b := by revert a b; decide

private lemma flipsc (z : List L) : sc (z.map (fun a => (a.1,!a.2))) = sc z := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    cases z with
    | nil => rfl
    | cons b z => simpa only [List.map_cons,sc,fw] using congrArg (fun n => w a b + n) ih

private lemma redDef (l r : List L) (hl : IsReduced l) (hr : IsReduced r) : |sc (reduce (l ++ r)) - sc l - sc r| ≤ 3 := by
  obtain ⟨u,v,t,hu,hv,ht⟩ := decomp l r hl hr
  have negsc : sc (invRev t) = -sc t := by simp [invRev,List.map_reverse,revsc,flipsc,Prod.map]
  have h1 := join u t; have h2 := join (invRev t) v; have h3 := join u v
  rw [abs_le] at h1 h2 h3 ⊢; rw [negsc] at h2; rw [ht,hu,hv]; omega

private lemma bounded (xs : List Lattice) (h : ∀ g ∈ xs, IsBasedGeodesic g) : sc xs.prod.1.toWord ≤ 3 * (xs.length : ℤ) := by
  induction xs with
  | nil => simp [sc]
  | cons g xs ih =>
    have p := (h g (by simp)).1
    have e := revsc g.1.toWord
    rw [show g.1.toWord.reverse = g.1.toWord from p] at e
    have d := redDef g.1.toWord xs.prod.1.toWord isReduced_toWord isReduced_toWord
    specialize ih (fun a ha => h a (by simp [ha]))
    simp only [List.prod_cons,Prod.fst_mul,toWord_mul,List.length_cons,Nat.cast_add,Nat.cast_one]; rw [abs_le] at d; omega

private lemma propW (n : ℕ) : IsReduced (word n) ∧ sc (word n) = 4*n := by
  induction n with
  | zero => simp [word,FreeGroup.IsReduced,sc]
  | succ n ih =>
    obtain ⟨r,hr⟩ : ∃ r, word n = (false,false)::r := by cases n <;> exact ⟨_,rfl⟩
    rw [hr] at ih
    obtain ⟨i,j⟩ := ih
    constructor
    · simpa [word,hr,FreeGroup.IsReduced,List.isChain_cons_cons] using i
    · simp only [word,hr,List.cons_append,List.nil_append,sc]; change 1+(1+(1+(1+sc ((false,false)::r)))) = _; omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1904_11237.main) := by
  rintro ⟨R,h⟩
  obtain ⟨xs,hx,hp,hlen⟩ := h (mk (word (R+1)),1)
  have hb := bounded xs hp
  rw [hx] at hb
  change sc (reduce (word (R+1))) ≤ _ at hb
  obtain ⟨hr,hs⟩ := propW (R+1)
  have he : reduce (word (R+1)) = word (R+1) := hr.reduce_eq
  rw [he,hs] at hb
  omega
