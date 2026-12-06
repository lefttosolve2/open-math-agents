import OMAStatements.S_oeis_a288511

namespace OMA.P_oeis_a288511
open OMA.S_oeis_a288511

inductive B | o | t | r deriving DecidableEq
inductive P | s0 | s1 | s2 | s3 | s4 | s5 | s6 | s7 | s8 | s9 deriving DecidableEq

def dg : B → List Bool | .o => [true,false] | .t => [true,false,false] | .r => [true,false,false,false]
def sb : B → List B | .o => [.t] | .t => [.r] | .r => [.o,.o,.t]
def nx : P → P | .s0 => .s1 | .s1 => .s2 | .s2 => .s3 | .s3 => .s4 | .s4 => .s5 | .s5 => .s6 | .s6 => .s7 | .s7 => .s8 | .s8 => .s9 | .s9 => .s0
def sx : P → List B
  | .s0 => [.o,.o,.t] | .s1 => [.t,.t,.o] | .s2 => [.r,.r] | .s3 => [.t,.o,.o] | .s4 => [.r,.t]
  | .s5 => [.o,.t,.o] | .s6 => [.t,.r] | .s7 => [.r,.o,.o] | .s8 => [.o,.t,.t] | .s9 => [.t,.r,.o]
def em : P → List B | .s2 => [.o,.o] | .s4 | .s7 => [.o] | .s9 => [.r] | _ => []
def ex : P → ℕ | .s0 | .s4 | .s8 => 0 | _ => 1
def lf : P → Bool | .s0 | .s2 | .s4 | .s6 | .s8 => true | _ => false
def fr (p : P) := if lf p then [false,false,false] else [false]
def ef (p : P) : List B := if lf p then [.o,.r] else []
def enc (w : List B) := w.flatMap dg

structure St where
  p : P
  b : List B
  o : ℕ
def St.bs (s : St) := fr s.p ++ enc s.b ++ enc (sx s.p) ++ List.replicate s.o true
def St.st (s : St) : St := ⟨nx s.p, ef s.p ++ s.b.flatMap sb ++ em s.p, ex s.p + s.o⟩

private lemma ap1 (a z : List Bool) : rewrite (a ++ true :: z) = rewrite a ++ rewrite (true :: z) := by
  induction a using rewrite.induct with
  | case1 => simp [rewrite]
  | case2 b => cases b <;> simp [rewrite]
  | case3 w ih => simp [rewrite, ih]
  | case4 w ih => simp [rewrite, ih]
  | case5 w ih => simpa [rewrite] using congrArg (false :: ·) ih
  | case6 w ih => simpa [rewrite] using congrArg (true :: ·) ih

private lemma ow : ∀ t, rewrite (List.replicate t true) = List.replicate t true
  | 0 => by simp [rewrite]
  | 1 => by simp [rewrite]
  | t + 2 => by simpa [List.replicate_succ, rewrite] using congrArg (true :: ·) (ow (t + 1))

private lemma ap1s (a : List Bool) (t : ℕ) : rewrite (a ++ List.replicate t true) = rewrite a ++ List.replicate t true := by
  cases t with
  | zero => simp
  | succ t => rw [List.replicate_succ, ap1]; exact congrArg (rewrite a ++ ·) (ow (t+1))

private lemma sh (bs : List B) (p : P) : ∃ t, enc bs ++ enc (sx p) = true :: t := by
  cases bs with
  | nil => cases p <;> exact ⟨_, rfl⟩
  | cons k _ => cases k <;> exact ⟨_, rfl⟩

private lemma bsh (k : B) : rewrite (dg k) ++ [false,false] = [false,false] ++ enc (sb k) := by
  cases k <;> simp [dg, sb, enc, rewrite]

private lemma sxsh (p : P) :
    rewrite (enc (sx p)) = [false,false] ++ enc (em p) ++ enc (sx (nx p)) ++ List.replicate (ex p) true := by
  cases p <;> simp [enc, sx, em, nx, dg, ex, rewrite]

private lemma fsh (p : P) : rewrite (fr p) ++ [false,false] = fr (nx p) ++ enc (ef p) := by
  cases p <;> simp [fr, lf, nx, ef, enc, dg, rewrite]

private lemma ish (bs : List B) (p : P) :
    rewrite (enc bs ++ enc (sx p)) =
      [false,false] ++ enc (bs.flatMap sb) ++ enc (em p) ++ enc (sx (nx p)) ++ List.replicate (ex p) true := by
  induction bs with
  | nil => simpa [enc] using sxsh p
  | cons k ks ih =>
    change rewrite ((dg k ++ enc ks) ++ enc (sx p)) = _
    obtain ⟨t, ht⟩ := sh ks p
    rw [List.append_assoc, ht, ap1, ← ht, ih]
    simp only [enc, List.flatMap_cons, List.flatMap_append, List.append_assoc] at *
    simpa only [enc, List.append_assoc, List.replicate_append_replicate] using congrArg
      (· ++ (enc (ks.flatMap sb) ++ enc (em p) ++ enc (sx (nx p)) ++ List.replicate (ex p) true)) (bsh k)

private lemma stc (s : St) : rewrite s.bs = s.st.bs := by
  obtain ⟨p, bs, t⟩ := s
  obtain ⟨z, hz⟩ := sh bs p
  simp only [St.bs, St.st]
  rw [ap1s, List.append_assoc (fr p), hz, ap1, ← hz, ish]
  simp only [enc, List.flatMap_append, List.replicate_append_replicate, List.append_assoc] at *
  simpa only [enc, List.append_assoc, List.replicate_append_replicate] using congrArg
    (· ++ (enc (bs.flatMap sb) ++ enc (em p) ++ enc (sx (nx p)) ++ List.replicate (ex p) true ++ List.replicate t true)) (fsh p)

def sts : ℕ → St | 0 => ⟨.s0, [.t], 4⟩ | n+1 => (sts n).st

private lemma rep (n : ℕ) : word (n+6) = (sts n).bs := by
  induction n with
  | zero => simp [word, rewrite, sts, St.bs, fr, lf, enc, dg, sx]
  | succ n ih => exact (congrArg rewrite ih).trans (stc _)

def tot (f : B → ℤ) : List B → ℤ | [] => 0 | k :: ks => f k + tot f ks
private lemma tap (f : B → ℤ) (a b : List B) : tot f (a ++ b) = tot f a + tot f b := by
  induction a <;> simp [tot, *, Int.add_assoc]
private lemma tsb (f : B → ℤ) (a : List B) : tot f (a.flatMap sb) = tot (fun k => tot f (sb k)) a := by
  induction a <;> simp [tot, tap, *]

def bw : ℕ → B → ℤ | 0, k => (dg k).length | n+1, k => tot (bw n) (sb k)
def qw : ℕ → P → ℤ
  | 0, p => (fr p).length + (enc (sx p)).length
  | n+1, p => qw n (nx p) + tot (bw n) (ef p) + tot (bw n) (em p) + ex p
def fu (n : ℕ) (s : St) : ℤ := qw n s.p + tot (bw n) s.b + s.o

private lemma elen (ks : List B) : ((enc ks).length : ℤ) = tot (bw 0) ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => change ((dg k ++ enc ks).length : ℤ) = bw 0 k + tot (bw 0) ks; simp [ih, bw]

private lemma fu0 (s : St) : (s.bs.length : ℤ) = fu 0 s := by
  simp only [St.bs, fu, qw, List.length_append, List.length_replicate, Int.natCast_add]
  rw [elen s.b]; omega

private lemma fus (n : ℕ) (s : St) : fu n s.st = fu (n+1) s := by
  simp only [fu, St.st, tap, tsb, Int.natCast_add, qw]
  change _ = _ + tot (fun k => tot (bw n) (sb k)) s.b + _; omega

private lemma fw (m t : ℕ) : ((word (m+t+6)).length : ℤ) = fu t (sts m) := by
  induction t generalizing m with
  | zero => simpa [rep] using fu0 (sts m)
  | succ t ih => rw [show m+(t+1)+6 = (m+1)+t+6 by omega, ih]; exact fus _ _

def recf (f : ℕ → ℤ) := 2*f 12 - f 11 + 2*f 10 - 4*f 9 + 4*f 8 - 4*f 7 + 4*f 6 - 4*f 5 + 4*f 4 - 3*f 3 + 2*f 2 - 3*f 1 + 2*f 0
def sat (f : ℕ → ℤ) : Prop := f 13 = recf f

private lemma asat {f g : ℕ → ℤ} (hf : sat f) (hg : sat g) : sat (fun i => f i + g i) := by simp only [sat, recf] at *; omega
private lemma csat (z : ℤ) : sat (fun _ => z) := by dsimp [sat, recf]; omega
private lemma bsat (k : B) : sat (bw · k) := by cases k <;> unfold sat <;> decide
private lemma qsat (p : P) : sat (qw · p) := by cases p <;> unfold sat <;> decide
private lemma lsat (ks : List B) : sat (fun i => tot (bw i) ks) := by
  induction ks with | nil => exact csat 0 | cons k ks ih => exact asat (bsat k) ih

private lemma ssat (s : St) : sat (fu · s) := asat (asat (qsat s.p) (lsat s.b)) (csat s.o)

private lemma wrec (m : ℕ) : ((word (m+6+13)).length : ℤ) = recf (fun i => (word (m+6+i)).length) := by
  have h (i : ℕ) : ((word (m+6+i)).length : ℤ) = fu i (sts m) := by rw [show m+6+i=m+i+6 by omega, fw]
  simpa only [sat, h, recf] using ssat (sts m)

private lemma srec (m : ℕ) : source (m+6+13) = recf (fun i => source (m+6+i)) := by
  change source ((m+3)+16) = _; rw [source.eq_17]; rfl

private lemma init (n : ℕ) (hn : n < 19) : ((word n).length : ℤ) = source n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp [word, rewrite, source]
  | j+6 =>
    rw [show ((word (j+6)).length : ℤ) = fu j (sts 0) by simpa using fw 0 j]
    match j with
    | 0|1|2|3|4|5|6|7|8|9|10|11|12 => decide
    | _ + 13 => omega

private theorem al (n : ℕ) : ((word n).length : ℤ) = source n := by
  induction n using Nat.strong_induction_on with | h n ih =>
  by_cases hn : n < 19; · exact init n hn
  let m := n-19
  have hn' : n = m+6+13 := by dsimp [m]; omega
  have hi (i : ℕ) (hi : i < 13) : ((word (m+6+i)).length : ℤ) = source (m+6+i) := ih _ (by omega)
  rw [hn', wrec, srec]; simp (disch := decide) only [recf, hi]

end OMA.P_oeis_a288511

theorem OMA.solution : type_of% @OMA.S_oeis_a288511.main := OMA.P_oeis_a288511.al
