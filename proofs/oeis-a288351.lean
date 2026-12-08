import OMAStatements.S_oeis_a288351

/-!
A288351, counting form. The argument and most lemmas are from the proof by
@LRC07 (after the original Lean solution by @ceejcake, #60051): differences
and products at most eight suffice, and a bad word stays bad when one removes
its first digit or contracts an adjacent pair.

The tables of bad words are not written out here. The kernel computes them
level by level (`gen`) and checks each lookup tree (`ok`). Lookups use
`Tree.rec` and plain `Nat` operations, because that keeps kernel memory low.
-/

namespace SmallDigits
open OMA.S_oeis_a288351

noncomputable section

inductive Tree where
  | e
  | n (x : ℕ) (l r : Tree)
open SmallDigits.Tree

def has (T : Tree) : ℕ → Bool :=
  T.rec (fun _ => false) fun a _ _ l r x => bif x.ble a then (bif a.ble x then true else l x) else r x

-- The first digit is the units digit. Prefix r has place value b.
def inspect (T : Tree) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | m+1, w, r, b =>
    has T (r.add (b.mul ((((w.mod 10).sub (w.div 10 |>.mod 10)).add ((w.div 10 |>.mod 10).sub (w.mod 10))).add
      (Nat.mul 10 (w.div 10 |>.div 10))))) &&
    (Nat.ble 9 ((w.mod 10).mul (w.div 10 |>.mod 10)) ||
      has T (r.add (b.mul (((w.mod 10).mul (w.div 10 |>.mod 10)).add (Nat.mul 10 (w.div 10 |>.div 10)))))) &&
    inspect T m (w.div 10) (r.add (b.mul (w.mod 10))) (b.mul 10)

theorem insp (T m w r b) : inspect T (m+1) w r b =
    (has T (r + b * (w%10 - w/10%10 + (w/10%10 - w%10) + 10*(w/10/10))) &&
    (Nat.ble 9 (w%10*(w/10%10)) || has T (r + b * (w%10*(w/10%10) + 10*(w/10/10)))) &&
    inspect T m (w/10) (r+b*(w%10)) (b*10)) := rfl

def build : ℕ → List ℕ → Tree
  | 0, _ => e
  | f+1, l => match l.drop (l.length/2) with
    | [] => e
    | a :: r => n a (build f (l.take (l.length/2))) (build f r)

def gen (m : ℕ) (L : List ℕ) : List ℕ :=
  L.flatMap fun t => ((List.range 9).map (· + 1 + 10*t)).filter (inspect (build 13 L) m · 0 1)

def ok : ℕ → ℕ → List ℕ → Bool
  | 0, _, L => L.isEmpty
  | f+1, m, L => L.all (has (build 13 L)) && ok f (m+1) (gen m L)

/-- Evaluation using only magnitude of a difference and products no larger than eight. -/
inductive Makes : List ℕ → ℕ → Prop where
  | digit (x : ℕ) (h : x ≤ 9) : Makes [x] x
  | diff {s t x y} : Makes s x → Makes t y → Makes (s++t) (x-y+(y-x))
  | mul {s t x y} : Makes s x → Makes t y → x*y ≤ 8 → Makes (s++t) (x*y)

theorem formula {s x} (h : Makes s x) :
    ∃ f : Formula, f.digits = s ∧ f.eval = some (x : ℚ) := by
  induction h with
  | digit x => exact ⟨.digit x,rfl,rfl⟩
  | @diff s t x y _ _ l r =>
    obtain ⟨a,ha,va⟩ := l
    obtain ⟨b,hb,vb⟩ := r
    rcases le_total y x with h | h
    · exact ⟨.sub a b, by simp [Formula.digits,ha,hb],
        by simp [Formula.eval,va,vb,Nat.sub_eq_zero_of_le h,Nat.cast_sub h]⟩
    · exact ⟨.neg (.sub a b), by simp [Formula.digits,ha,hb],
        by simp [Formula.eval,va,vb,Nat.sub_eq_zero_of_le h,Nat.cast_sub h]⟩
  | mul _ _ _ l r =>
    obtain ⟨a,ha,va⟩ := l
    obtain ⟨b,hb,vb⟩ := r
    exact ⟨.mul a b, by simp [Formula.digits,ha,hb], by simp [Formula.eval,va,vb]⟩

structure Piece where
  ds : List ℕ
  val : ℕ
  small : val ≤ 9
  built : Makes ds val

def digits (xs : List Piece) := xs.flatMap Piece.ds

def Bad (xs : List Piece) := ¬ Makes (digits xs) 0

theorem tailBad {x xs} (h : Bad (x :: xs)) : Bad xs := by
  intro t
  apply h
  simpa [digits] using Makes.mul x.built t (by simp)

def code : List Piece → ℕ
  | [] => 0
  | x :: xs => x.val + 10*code xs

theorem code_mod (x xs) : code (x :: xs) % 10 = x.val := by
  rw [code,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by have := x.small; omega)]

theorem code_div (x xs) : code (x :: xs) / 10 = code xs := by
  rw [code,Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt (show x.val < 10 by have := x.small; omega),zero_add]

theorem code_append (l r) : code (l ++ r) = code l + 10^l.length * code r := by
  induction l with
  | nil => simp [code]
  | cons x l ih => simp only [List.cons_append,code,ih,List.length_cons,pow_succ]; ring


def Covers (m : ℕ) (L : List ℕ) : Prop :=
  ∀ w : List Piece, w.length = m → Bad w → code w ∈ L

theorem inspect_bad {T : Tree} {m : ℕ} (cov : ∀ w : List Piece, w.length = m → Bad w → has T (code w) = true)
    (l w : List Piece) (len : l.length + w.length = m+1) (bad : Bad (l ++ w)) :
    inspect T (w.length-1) (code w) (code l) (10^l.length) = true := by
  induction w generalizing l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have con (z : ℕ) (hz : z ≤ 9) (hm : Makes (x.ds++y.ds) z) :
          has T (code l + 10^l.length*(z + 10*code ys)) = true := by
        let c : Piece := ⟨_,z,hz,hm⟩
        have h := cov (l ++ c :: ys) (by simp at len ⊢; omega) (by
          intro ht
          apply bad
          simpa [digits,c,List.append_assoc] using ht)
        rw [code_append,code] at h
        exact h
      have nxt := ih (l++[x]) (by simp at len ⊢; omega) (by simpa using bad)
      simp only [List.length_cons,Nat.add_sub_cancel,List.length_append,
        code_append,show code [x] = x.val by simp [code]] at nxt
      simp only [List.length_cons,Nat.add_sub_cancel,insp,code_mod,code_div,Bool.and_eq_true,
        Bool.or_eq_true,Nat.ble_eq]
      refine ⟨⟨con _ (by have := x.small; have := y.small; omega)
        (.diff x.built y.built),?_⟩,nxt⟩
      rcases le_or_gt 9 (x.val*y.val) with h|h
      · exact Or.inl h
      exact Or.inr (con _ (by omega) (.mul x.built y.built (by omega)))

theorem absorb {s : List ℕ} (h : Makes s 0) (t : List Piece) :
    Makes (s ++ digits t) 0 := by
  induction t using List.reverseRecOn with
  | nil => simpa [digits] using h
  | append_singleton t x ih =>
    simpa [digits,List.append_assoc] using Makes.mul ih x.built (by simp)

theorem advance {m L} (c : Covers m L) (a : L.all (has (build 13 L)) = true) :
    Covers (m+1) (gen m L) := by
  rintro (_|⟨⟨s,d,sm,b⟩,xs⟩) len bad
  · simp at len
  have eq : xs.length = m := by simpa using len
  have pos : 0 < d := by
    by_contra! z
    have e : d = 0 := by omega
    subst d
    exact bad (absorb b xs)
  have yes := inspect_bad (fun w l b => List.all_eq_true.mp a _ (c w l b)) []
    ((⟨s,d,sm,b⟩ : Piece) :: xs) (by simpa using len)
    (show Bad ([] ++ (⟨s,d,sm,b⟩ : Piece) :: xs) from bad)
  change inspect _ (xs.length+1-1) (d+10*code xs) 0 (10^0) = true at yes
  rw [Nat.add_sub_cancel,eq,pow_zero] at yes
  change d + 10*code xs ∈ gen m L
  simp only [gen, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range]
  exact ⟨code xs, c xs eq (tailBad bad), ⟨d-1, by omega, by omega⟩, yes⟩

theorem run : ∀ f m L, Covers m L → ok f m L = true → Covers (m+f) []
  | 0, m, L, c, h => by
    simp [ok] at h
    subst h
    exact c
  | f+1, m, L, c, h => by
    simp only [ok, Bool.and_eq_true] at h
    have := run f (m+1) _ (advance c h.1) h.2
    rwa [show m+1+f = m+(f+1) by omega] at this

def L1 : List ℕ := (List.range 9).map (· + 1)

set_option maxRecDepth 100000 in
theorem checks : ok 7 1 L1 = true := by
  decide +kernel

theorem initial : Covers 1 L1 := by
  intro w hw bad
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hw
  have pos : 0 < x.val := by
    by_contra! hn
    apply bad
    have h := x.built
    rw [show x.val = 0 by omega] at h
    simpa [digits] using h
  have bound := x.small
  simp only [code, L1, List.mem_map, List.mem_range]
  exact ⟨x.val - 1, by omega, by omega⟩

theorem enough (xs : List Piece) (h : 8 ≤ xs.length) : Makes (digits xs) 0 := by
  by_contra bad
  have short : ∀ w : List Piece, Bad w → w.length < 8 := by
    intro w
    induction w with
    | nil => simp
    | cons x xs ih =>
      intro hb
      have ht := ih (tailBad hb)
      by_contra! big
      have he : (x :: xs).length = 8 := by simp at big ⊢; omega
      simpa using run 7 1 L1 initial checks _ he hb
  exact (short xs bad).not_ge h

theorem smallValues (s : List ℕ) (hn : 8 ≤ s.length) (h : ∀ x ∈ s, x ≤ 9) :
    Makes s 0 := by
  let p (d : ℕ) : Piece := ⟨[min d 9],min d 9,min_le_right _ _,.digit _ (min_le_right _ _)⟩
  have eq : digits (s.map p) = s := by
    have hx : s.map (fun d => min d 9) = s :=
      List.map_congr_left (g := id) (fun d hd => min_eq_left (h d hd)) |>.trans (List.map_id _)
    have aux (w : List ℕ) : digits (w.map p) = w.map (fun d => min d 9) := by
      induction w with
      | nil => rfl
      | cons d w ih => simp [digits] at ih; simp [digits,p] at ih ⊢; exact ih
    exact (aux s).trans hx
  exact eq ▸ enough (s.map p) (by simpa)

end

end SmallDigits

open SmallDigits OMA.S_oeis_a288351

theorem OMA.solution : type_of% @OMA.S_oeis_a288351.main := by
  classical
  intro n hn
  unfold OMA.S_oeis_a288351.a
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _
  rw [not_not]
  obtain ⟨f,hf,he⟩ := formula (smallValues (List.ofFn (fun i => (s i : ℕ) + 1))
    (by simpa) (by
      intro d hd
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
      have := (s i).isLt
      omega))
  exact ⟨f,hf, by simpa using he⟩
