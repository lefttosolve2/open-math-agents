import OMAStatements.S_oeis_a138099
import Mathlib

theorem q0 {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h

theorem q1 {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h

noncomputable section

namespace D5.S3.Combinatorics.Polyomino.IrwinA138099HookSum

def triangleEntry (k j : ℕ) : ℕ := j + k / 2

def trianglePrefix (k : ℕ) : ℕ :=
  (Finset.range k).sum (fun i => (i + 2) / 2)

def IsSourceSequence (a : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, 1 ≤ j → j ≤ (k + 1) / 2 →
    a (trianglePrefix (k - 1) + j) = triangleEntry k j

def legDirection (leg : ℕ) : ℤ × ℤ :=
  match leg % 4 with
  | 0 => (-1, 0)
  | 1 => (0, 1)
  | 2 => (1, 0)
  | _ => (0, -1)

structure WalkState where
  cell : ℤ × ℤ
  leg : ℕ
  used : ℕ

def advance (s : WalkState) : WalkState :=
  let d := legDirection s.leg
  let p := (s.cell.1 + d.1, s.cell.2 + d.2)
  if s.used + 1 = s.leg / 2 + 1 then
    ⟨p, s.leg + 1, 0⟩
  else
    ⟨p, s.leg, s.used + 1⟩

def walk : ℕ → WalkState
  | 0 => ⟨(0, 0), 0, 0⟩
  | n + 1 => advance (walk n)

def IsSourceSpiral (T : ℕ → Finset (ℤ × ℤ)) : Prop :=
  T 0 = ∅ ∧ ∀ n : ℕ, T (n + 1) = insert (walk n).cell (T n)

def hookLength (D : Finset (ℤ × ℤ)) (c : ℤ × ℤ) : ℕ :=
  1 + (D.filter (fun d => d.2 = c.2 ∧ c.1 < d.1)).card +
    (D.filter (fun d => d.1 = c.1 ∧ c.2 < d.2)).card

def hookSum (D : Finset (ℤ × ℤ)) : ℕ :=
  D.sum (fun c => hookLength D c)

def claim : Prop :=
  (∃ a : ℕ → ℕ, IsSourceSequence a) ∧
  (∃ T : ℕ → Finset (ℤ × ℤ), IsSourceSpiral T) ∧
  ∀ (a : ℕ → ℕ) (T : ℕ → Finset (ℤ × ℤ)),
    IsSourceSequence a → IsSourceSpiral T →
      ∀ n : ℕ, 1 ≤ n →
        (a n : ℤ) = (hookSum (T n) : ℤ) - (hookSum (T (n - 1)) : ℤ)

open Finset

private theorem q2 (k : ℕ) : trianglePrefix (k+1) = trianglePrefix k + (k+2)/2 := by
  exact Finset.sum_range_succ (fun i => (i+2)/2) k

private theorem q3 : StrictMono trianglePrefix := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [q2]
  omega

private theorem q4 (k : ℕ) : k ≤ trianglePrefix k := by
  exact q3.id_le k

private theorem q5 (m : ℕ) : trianglePrefix (2*m) = m*m+m := by
  induction m with
  | zero => simp [trianglePrefix]
  | succ m ih =>
    rw [show 2*(m+1) = (2*m+1)+1 by omega, q2, q2, ih]
    have h₁ : (2*m+2)/2 = m+1 := by omega
    have h₂ : (2*m+1+2)/2 = m+1 := by omega
    rw [h₁,h₂]
    ring

private theorem q6 (m : ℕ) : trianglePrefix (2*m+1) = (m+1)*(m+1) := by
  rw [q2, q5]
  have h : (2*m+2)/2 = m+1 := by omega
  rw [h]
  ring

private def q7 (n : ℕ) : ℕ := Nat.find (show ∃ k, n ≤ trianglePrefix k from ⟨n, q4 n⟩)

private theorem q8 (n : ℕ) : n ≤ trianglePrefix (q7 n) := by
  unfold q7
  exact Nat.find_spec (show ∃ k, n ≤ trianglePrefix k from ⟨n,q4 n⟩)

private theorem q9 (n k : ℕ) (h : k < q7 n) : trianglePrefix k < n := by
  have := Nat.find_min (show ∃ k, n ≤ trianglePrefix k from ⟨n,q4 n⟩) h
  omega

private theorem row_at (k j : ℕ) (hk : 1 ≤ k) (hj : 1 ≤ j) (hj' : j ≤ (k+1)/2) :
    q7 (trianglePrefix (k-1)+j) = k := by
  apply le_antisymm
  · apply Nat.find_min'
    have h : trianglePrefix k = trianglePrefix (k-1)+(k+1)/2 := by
      convert q2 (k-1) using 1 <;> congr 1 <;> omega
    omega
  · by_contra hn
    have hlt : q7 (trianglePrefix (k-1)+j) ≤ k-1 := by omega
    have hle := q3.monotone hlt
    have hs := q8 (trianglePrefix (k-1)+j)
    omega

private def qa (n : ℕ) : ℕ := n - trianglePrefix (q7 n - 1) + q7 n / 2

private theorem qb : IsSourceSequence qa := by
  intro k hk j hj hj'
  simp only [qa, row_at k j hk hj hj', triangleEntry]
  omega

private theorem qc (n : ℕ) (hn : 1 ≤ n) :
    ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ j ≤ (k+1)/2 ∧ n = trianglePrefix (k-1)+j := by
  let k := q7 n
  have hk : 1 ≤ k := by
    have hs := q8 n
    by_contra h
    have hz : q7 n = 0 := by exact Nat.eq_zero_of_not_pos h
    rw [hz] at hs
    simp [trianglePrefix] at hs
    omega
  have hp : trianglePrefix (k-1) < n := q9 n (k-1) (by omega)
  have hs := q8 n
  have he : trianglePrefix k = trianglePrefix (k-1)+(k+1)/2 := by
    convert q2 (k-1) using 1 <;> congr 1 <;> omega
  refine ⟨k,n-trianglePrefix (k-1),hk,by omega,?_,by omega⟩
  change n ≤ trianglePrefix k at hs
  omega

private def diagram (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range n).image (fun i => (walk i).cell)

private theorem qd : IsSourceSpiral diagram := by
  constructor
  · rfl
  · intro n
    simp only [diagram, Finset.range_add_one, Finset.image_insert]

private theorem qe (T : ℕ → Finset (ℤ × ℤ)) (hT : IsSourceSpiral T) (n : ℕ) :
    T n = diagram n := by
  induction n with
  | zero => exact hT.1
  | succ n ih => rw [hT.2,qd.2,ih]

open Finset

private theorem qf (D : Finset (ℤ × ℤ)) (p : ℤ × ℤ) (hp : p ∉ D)
    (P : ℤ × ℤ → Prop) [DecidablePred P] :
    ((insert p D).filter P).card = (D.filter P).card + if P p then 1 else 0 := by
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hp])]
  · omega

private theorem qg (D : Finset (ℤ × ℤ)) (p c : ℤ × ℤ) (hp : p ∉ D) :
    hookLength (insert p D) c = hookLength D c +
      (if p.2 = c.2 ∧ c.1 < p.1 then 1 else 0) +
      (if p.1 = c.1 ∧ c.2 < p.2 then 1 else 0) := by
  simp only [hookLength, qf D p hp]
  omega

private theorem qh (D : Finset (ℤ × ℤ)) (p : ℤ × ℤ) (hp : p ∉ D) :
    (D.filter (fun c => c.2 = p.2)).card =
      (D.filter (fun c => c.2 = p.2 ∧ c.1 < p.1)).card +
      (D.filter (fun c => c.2 = p.2 ∧ p.1 < c.1)).card := by
  have he : D.filter (fun c => c.2 = p.2) =
      D.filter (fun c => c.2 = p.2 ∧ c.1 < p.1) ∪
      D.filter (fun c => c.2 = p.2 ∧ p.1 < c.1) := by
    ext c
    simp only [mem_filter,mem_union]
    constructor
    · rintro ⟨hc,hy⟩
      have hx : c.1 ≠ p.1 := by
        intro hx
        have : c = p := Prod.ext hx hy
        subst c
        exact hp hc
      by_cases h : c.1 < p.1
      · exact Or.inl ⟨hc,hy,h⟩
      · exact Or.inr ⟨hc,hy,by omega⟩
    · tauto
  rw [he,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro c hc hc'
  simp only [mem_filter] at hc hc'
  omega

private theorem qi (D : Finset (ℤ × ℤ)) (p : ℤ × ℤ) (hp : p ∉ D) :
    (D.filter (fun c => c.1 = p.1)).card =
      (D.filter (fun c => c.1 = p.1 ∧ c.2 < p.2)).card +
      (D.filter (fun c => c.1 = p.1 ∧ p.2 < c.2)).card := by
  have he : D.filter (fun c => c.1 = p.1) =
      D.filter (fun c => c.1 = p.1 ∧ c.2 < p.2) ∪
      D.filter (fun c => c.1 = p.1 ∧ p.2 < c.2) := by
    ext c
    simp only [mem_filter,mem_union]
    constructor
    · rintro ⟨hc,hx⟩
      have hy : c.2 ≠ p.2 := by
        intro hy
        have : c = p := Prod.ext hx hy
        subst c
        exact hp hc
      by_cases h : c.2 < p.2
      · exact Or.inl ⟨hc,hx,h⟩
      · exact Or.inr ⟨hc,hx,by omega⟩
    · tauto
  rw [he,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro c hc hc'
  simp only [mem_filter] at hc hc'
  omega

private theorem qj (D : Finset (ℤ × ℤ)) (p : ℤ × ℤ) (hp : p ∉ D) :
    hookSum (insert p D) = hookSum D + 1 +
      (D.filter (fun c => c.2 = p.2)).card +
      (D.filter (fun c => c.1 = p.1)).card := by
  unfold hookSum
  rw [sum_insert hp]
  simp_rw [qg D p _ hp]
  rw [sum_add_distrib,sum_add_distrib]
  have hsum (P : ℤ × ℤ → Prop) [DecidablePred P] :
      ∑ c ∈ D, (if P c then 1 else 0) = (D.filter P).card := by
    exact Finset.sum_boole P D
  rw [hsum,hsum]
  have hr := qh D p hp
  have hc := qi D p hp
  unfold hookLength
  have he₂ : (D.filter (fun c => p.2 = c.2 ∧ c.1 < p.1)) =
      D.filter (fun c => c.2 = p.2 ∧ c.1 < p.1) := by ext c; simp [eq_comm]
  have he₃ : (D.filter (fun c => p.1 = c.1 ∧ c.2 < p.2)) =
      D.filter (fun c => c.1 = p.1 ∧ c.2 < p.2) := by ext c; simp [eq_comm]
  rw [he₂,he₃]
  simp only [lt_self_iff_false,and_false,ite_false,add_zero]
  omega

open Finset

def frame (o : ℤ × ℤ) (s : ℤ) (u : ℤ × ℤ) : ℤ × ℤ :=
  o + (s, s) * u

private def box (w h : ℕ) (o : ℤ × ℤ) (s : ℤ) : Finset (ℤ × ℤ) :=
  ((Ico 0 (w : ℤ)) ×ˢ (Ico 0 (h : ℤ))).image (frame o s)

private theorem qk (o : ℤ × ℤ) {s : ℤ} (hs : s ≠ 0) :
    Function.Injective (frame o s) := by
  intro u v he
  apply Prod.ext
  · apply mul_left_cancel₀ hs
    exact add_left_cancel (congrArg Prod.fst he)
  · apply mul_left_cancel₀ hs
    exact add_left_cancel (congrArg Prod.snd he)

private theorem ql (o : ℤ × ℤ) {s : ℤ} (hs : s*s = 1) :
    Function.Surjective (frame o s) := by
  intro c
  refine ⟨(s*(c.1-o.1),s*(c.2-o.2)),?_⟩
  apply Prod.ext <;> simp only [frame,Prod.fst_add,Prod.snd_add,Prod.fst_mul,Prod.snd_mul]
  · calc o.1+s*(s*(c.1-o.1)) = o.1+(s*s)*(c.1-o.1) := by ring
         _ = c.1 := by rw [hs]; ring
  · calc o.2+s*(s*(c.2-o.2)) = o.2+(s*s)*(c.2-o.2) := by ring
         _ = c.2 := by rw [hs]; ring

private theorem qm (w h : ℕ) (o : ℤ × ℤ) {s : ℤ} (hs : s ≠ 0) (a b : ℤ) :
    frame o s (a,b) ∈ box w h o s ↔ 0 ≤ a ∧ a < w ∧ 0 ≤ b ∧ b < h := by
  simp [box,Finset.mem_image, (qk o hs).eq_iff,and_assoc]

private theorem qn (w h : ℕ) (o : ℤ × ℤ) {s : ℤ} (hs : s ≠ 0) (a b i j : ℤ) :
    frame o s (i,j) ∈ box w h (frame o s (a,b)) s ↔
      a ≤ i ∧ i < a+w ∧ b ≤ j ∧ j < b+h := by
  have he : frame o s (i,j) = frame (frame o s (a,b)) s (i-a,j-b) := by
    apply Prod.ext <;> dsimp [frame] <;> ring
  rw [he,qm w h _ hs]
  omega

private theorem qo (w h : ℕ) (o : ℤ × ℤ) {s : ℤ} (hs : s ≠ 0) (a b : ℤ) :
    ((box w h o s).filter (fun c => c.2 = (frame o s (a,b)).2)).card =
      if 0 ≤ b ∧ b < h then w else 0 := by
  have he (u : ℤ × ℤ) : (frame o s u).2 = (frame o s (a,b)).2 ↔ u.2 = b := by
    simp only [frame,Prod.snd_add,Prod.snd_mul,add_right_inj]
    exact ⟨mul_left_cancel₀ hs, fun h => congrArg (s * ·) h⟩
  simp only [box,filter_image,he]
  rw [card_image_of_injective _ (qk o hs),
    filter_product_right (s := Ico 0 (w:ℤ)) (t := Ico 0 (h:ℤ)) (fun y : ℤ => y=b)]
  by_cases hb : 0 ≤ b ∧ b < h <;> simp [Finset.filter_eq',Int.card_Ico,hb]

private theorem qp (w h : ℕ) (o : ℤ × ℤ) {s : ℤ} (hs : s ≠ 0) (a b : ℤ) :
    ((box w h o s).filter (fun c => c.1 = (frame o s (a,b)).1)).card =
      if 0 ≤ a ∧ a < w then h else 0 := by
  have he (u : ℤ × ℤ) : (frame o s u).1 = (frame o s (a,b)).1 ↔ u.1 = a := by
    simp only [frame,Prod.fst_add,Prod.fst_mul,add_right_inj]
    exact ⟨mul_left_cancel₀ hs, fun h => congrArg (s * ·) h⟩
  simp only [box,filter_image,he]
  rw [card_image_of_injective _ (qk o hs),
    filter_product_left (s := Ico 0 (w:ℤ)) (t := Ico 0 (h:ℤ)) (fun x : ℤ => x=a)]
  by_cases ha : 0 ≤ a ∧ a < w <;> simp [Finset.filter_eq',Int.card_Ico,ha]

private theorem qq (m h : ℕ) (o : ℤ × ℤ) {s : ℤ} (hs : s*s = 1) :
    box m h o s ∪ box 1 h (frame o s (-1,0)) s =
      box (m+1) h (frame o s (-1,0)) s := by
  have hs0 : s ≠ 0 := by exact left_ne_zero_of_mul_eq_one hs
  ext c
  obtain ⟨⟨a,b⟩,rfl⟩ := ql o hs c
  simp only [mem_union,qm _ _ _ hs0,qn _ _ _ hs0]
  push_cast
  omega

private theorem qr (w m : ℕ) (o : ℤ × ℤ) {s : ℤ} (hs : s*s = 1) :
    box w m o s ∪ box w 1 (frame o s (0,m)) s = box w (m+1) o s := by
  have hs0 : s ≠ 0 := by exact left_ne_zero_of_mul_eq_one hs
  ext c
  obtain ⟨⟨a,b⟩,rfl⟩ := ql o hs c
  simp only [mem_union,qm _ _ _ hs0,qn _ _ _ hs0]
  push_cast
  omega

private theorem qs (m : ℕ) (o : ℤ × ℤ) {s : ℤ} (hs : s*s = 1) :
    box m m o s = box m m (frame o s ((m:ℤ)-1,(m:ℤ)-1)) (-s) := by
  have hs0 : s ≠ 0 := by exact left_ne_zero_of_mul_eq_one hs
  ext c
  obtain ⟨⟨a,b⟩,rfl⟩ := ql o hs c
  have he : frame o s (a,b) =
      frame (frame o s ((m:ℤ)-1,(m:ℤ)-1)) (-s) ((m:ℤ)-1-a,(m:ℤ)-1-b) := by
    apply Prod.ext <;> dsimp [frame] <;> ring
  rw [qm _ _ _ hs0,he,qm _ _ _ (neg_ne_zero.mpr hs0)]
  omega

private def qt (m t : ℕ) (o : ℤ × ℤ) (s : ℤ) : Finset (ℤ × ℤ) :=
  box m m o s ∪ box 1 t (frame o s (-1,0)) s

private def qu (m t : ℕ) (o : ℤ × ℤ) (s : ℤ) : Finset (ℤ × ℤ) :=
  box (m+1) m (frame o s (-1,0)) s ∪ box t 1 (frame o s (-1,m)) s

private theorem qv (o : ℤ × ℤ) (s a b i j : ℤ) :
    frame (frame o s (a,b)) s (i,j) = frame o s (a+i,b+j) := by
  apply Prod.ext <;> dsimp [frame] <;> ring

private theorem qw (t : ℕ) (o : ℤ × ℤ) (s : ℤ) :
    insert (frame o s (0,t)) (box 1 t o s) = box 1 (t+1) o s := by
  have he : (Finset.Ico (0:ℤ) 1) ×ˢ (Finset.Ico 0 ((t+1:ℕ):ℤ)) =
      insert (0,(t:ℤ)) ((Finset.Ico (0:ℤ) 1) ×ˢ (Finset.Ico 0 (t:ℤ))) := by
    ext u
    rcases u with ⟨x,y⟩
    simp only [Finset.mem_product,Finset.mem_Ico,Finset.mem_insert,Prod.mk.injEq]
    push_cast
    omega
  simp only [box,Nat.cast_one,he,Finset.image_insert]

private theorem qx (t : ℕ) (o : ℤ × ℤ) (s : ℤ) :
    insert (frame o s (t,0)) (box t 1 o s) = box (t+1) 1 o s := by
  have he : (Finset.Ico (0:ℤ) ((t+1:ℕ):ℤ)) ×ˢ (Finset.Ico (0:ℤ) 1) =
      insert ((t:ℤ),0) ((Finset.Ico (0:ℤ) (t:ℤ)) ×ˢ (Finset.Ico (0:ℤ) 1)) := by
    ext u
    rcases u with ⟨x,y⟩
    simp only [Finset.mem_product,Finset.mem_Ico,Finset.mem_insert,Prod.mk.injEq]
    push_cast
    omega
  simp only [box,Nat.cast_one,he,Finset.image_insert]

private theorem qy (m t : ℕ) (o : ℤ × ℤ) (s : ℤ) :
    insert (frame o s (-1,t)) (qt m t o s) = qt m (t+1) o s := by
  unfold qt
  rw [← Finset.union_insert, ← qw]
  congr 2
  rw [qv]
  simp

private theorem qz (m t : ℕ) (o : ℤ × ℤ) (s : ℤ) :
    insert (frame o s ((t:ℤ)-1,m)) (qu m t o s) = qu m (t+1) o s := by
  unfold qu
  rw [← Finset.union_insert, ← qx]
  congr 2
  rw [qv]
  congr 1

open Finset

private theorem qA (D E : Finset (ℤ × ℤ)) (hd : Disjoint D E)
    (P : ℤ × ℤ → Prop) [DecidablePred P] :
    ((D ∪ E).filter P).card = (D.filter P).card + (E.filter P).card := by
  rw [filter_union, card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))]

private theorem qB (m t : ℕ) (o : ℤ × ℤ) {s : ℤ} (hs : s*s = 1) :
    Disjoint (box m m o s) (box 1 t (frame o s (-1,0)) s) := by
  have hs0 : s ≠ 0 := by exact left_ne_zero_of_mul_eq_one hs
  apply disjoint_left.mpr
  intro c hc hc'
  obtain ⟨⟨a,b⟩,rfl⟩ := ql o hs c
  rw [qm _ _ _ hs0] at hc
  rw [qn _ _ _ hs0] at hc'
  norm_num at hc'
  omega

private theorem qC (m t : ℕ) (o : ℤ × ℤ) {s : ℤ} (hs : s*s = 1) :
    Disjoint (box (m+1) m (frame o s (-1,0)) s) (box t 1 (frame o s (-1,m)) s) := by
  have hs0 : s ≠ 0 := by exact left_ne_zero_of_mul_eq_one hs
  apply disjoint_left.mpr
  intro c hc hc'
  obtain ⟨⟨a,b⟩,rfl⟩ := ql o hs c
  rw [qn _ _ _ hs0] at hc hc'
  omega

private theorem qD (m t : ℕ) (ht : t < m) (o : ℤ × ℤ) {s : ℤ} (hs : s*s = 1) :
    frame o s (-1,t) ∉ qt m t o s ∧
    ((qt m t o s).filter (fun c => c.2 = (frame o s (-1,t)).2)).card = m ∧
    ((qt m t o s).filter (fun c => c.1 = (frame o s (-1,t)).1)).card = t := by
  have hs0 : s ≠ 0 := by exact left_ne_zero_of_mul_eq_one hs
  have hp : frame o s (-1,t) = frame (frame o s (-1,0)) s (0,t) := by
    rw [qv]; simp
  have hr₁ := qo m m o hs0 (-1) t
  have hc₁ := qp m m o hs0 (-1) t
  have hr₂ := qo 1 t (frame o s (-1,0)) hs0 0 t
  have hc₂ := qp 1 t (frame o s (-1,0)) hs0 0 t
  rw [← hp] at hr₂ hc₂
  refine ⟨?_,?_,?_⟩
  · simp only [qt,mem_union,qm _ _ _ hs0,qn _ _ _ hs0]
    omega
  · rw [qt,qA _ _ (qB m t o hs),hr₁,hr₂]
    split_ifs <;> omega
  · rw [qt,qA _ _ (qB m t o hs),hc₁,hc₂]
    norm_num

private theorem qE (m t : ℕ) (ht : t ≤ m) (o : ℤ × ℤ) {s : ℤ} (hs : s*s = 1) :
    frame o s ((t:ℤ)-1,m) ∉ qu m t o s ∧
    ((qu m t o s).filter (fun c => c.2 = (frame o s ((t:ℤ)-1,m)).2)).card = t ∧
    ((qu m t o s).filter (fun c => c.1 = (frame o s ((t:ℤ)-1,m)).1)).card = m := by
  have hs0 : s ≠ 0 := by exact left_ne_zero_of_mul_eq_one hs
  have hp₁ : frame o s ((t:ℤ)-1,m) = frame (frame o s (-1,0)) s (t,m) := by
    rw [qv]; congr 1 <;> simp <;> omega
  have hp₂ : frame o s ((t:ℤ)-1,m) = frame (frame o s (-1,m)) s (t,0) := by
    rw [qv]; congr 1 <;> simp <;> omega
  have hr₁ := qo (m+1) m (frame o s (-1,0)) hs0 t m
  have hc₁ := qp (m+1) m (frame o s (-1,0)) hs0 t m
  have hr₂ := qo t 1 (frame o s (-1,m)) hs0 t 0
  have hc₂ := qp t 1 (frame o s (-1,m)) hs0 t 0
  rw [← hp₁] at hr₁ hc₁
  rw [← hp₂] at hr₂ hc₂
  refine ⟨?_,?_,?_⟩
  · simp only [qu,mem_union,qn _ _ _ hs0]
    omega
  · rw [qu,qA _ _ (qC m t o hs),hr₁,hr₂]
    norm_num
  · rw [qu,qA _ _ (qC m t o hs),hc₁,hc₂]
    split_ifs <;> omega

private theorem qF (m t : ℕ) (ht : t < m) (o : ℤ × ℤ) {s : ℤ} (hs : s*s = 1) :
    hookSum (qt m (t+1) o s) = hookSum (qt m t o s) + (m+t+1) := by
  obtain ⟨hp,hr,hc⟩ := qD m t ht o hs
  rw [← qy, qj _ _ hp,hr,hc]
  omega

private theorem qG (m t : ℕ) (ht : t ≤ m) (o : ℤ × ℤ) {s : ℤ} (hs : s*s = 1) :
    hookSum (qu m (t+1) o s) = hookSum (qu m t o s) + (m+t+1) := by
  obtain ⟨hp,hr,hc⟩ := qE m t ht o hs
  rw [← qz, qj _ _ hp,hr,hc]
  omega

private def qH : ℕ → ℤ × ℤ
  | 0 => (0,0)
  | m+1 => if m=0 then (0,0) else frame (qH m) (if m%2 = 0 then (-1:ℤ) else 1) ((m:ℤ)-1,m)

private theorem qI (m : ℕ) : (if m%2 = 0 then (-1:ℤ) else 1) * (if m%2 = 0 then (-1:ℤ) else 1) = 1 := by
  split_ifs <;> norm_num

private theorem qJ (m : ℕ) : (if (m+1)%2 = 0 then (-1:ℤ) else 1) = -(if m%2 = 0 then (-1:ℤ) else 1) := by
  split_ifs <;> norm_num <;> omega

private theorem qK (m : ℕ) (hm : 1 ≤ m) :
    legDirection (2*m-2) = (-(if m%2 = 0 then (-1:ℤ) else 1),0) ∧
    legDirection (2*m-1) = (0,(if m%2 = 0 then (-1:ℤ) else 1)) ∧
    legDirection (2*m) = ((if m%2 = 0 then (-1:ℤ) else 1),0) := by
  have h₀ : (2*m-2)%4 = if m%2=0 then 2 else 0 := by split_ifs <;> omega
  have h₁ : (2*m-1)%4 = if m%2=0 then 3 else 1 := by split_ifs <;> omega
  have h₂ : (2*m)%4 = if m%2=0 then 0 else 2 := by split_ifs <;> omega
  by_cases he : m%2=0 <;> simp [legDirection,h₀,h₁,h₂,he]

private theorem qL {a b : WalkState} (hc : a.cell = b.cell)
    (hl : a.leg = b.leg) (hu : a.used = b.used) : a=b := by
  cases a
  cases b
  simp_all

private theorem qM (N l u t : ℕ) (o : ℤ × ℤ)
    (hw : walk N = ⟨o,l,u⟩) (ht : u+t < l/2+1) :
    walk (N+t) = ⟨(o.1+(t:ℤ)*(legDirection l).1,
      o.2+(t:ℤ)*(legDirection l).2),l,u+t⟩ := by
  induction t with
  | zero => simpa using hw
  | succ t ih =>
    have he : u+t < l/2+1 := by exact Nat.lt_of_succ_lt ht
    have ht' : u+t+1 ≠ l/2+1 := by exact Nat.ne_of_lt ht
    rw [show N+(t+1) = (N+t)+1 by omega,walk,ih he]
    unfold advance
    dsimp only
    rw [q1 ht']
    apply qL
    · apply Prod.ext <;> dsimp <;> push_cast <;> ring
    · rfl
    · dsimp; omega

private theorem qN (N l : ℕ) (o : ℤ × ℤ) (hw : walk N = ⟨o,l,0⟩) :
    walk (N+(l/2+1)) = ⟨(o.1+((l/2+1:ℕ):ℤ)*(legDirection l).1,
      o.2+((l/2+1:ℕ):ℤ)*(legDirection l).2),l+1,0⟩ := by
  have hseg := qM N l 0 (l/2) o hw (by omega)
  rw [show N+(l/2+1) = (N+l/2)+1 by omega,walk,hseg]
  unfold advance
  dsimp only
  rw [q0 (by omega)]
  apply qL
  · apply Prod.ext <;> dsimp <;> push_cast <;> ring
  · rfl
  · rfl

theorem qO (m : ℕ) (hm : 1 ≤ m) (o : ℤ × ℤ)
    (hw : walk (m*m-1) = ⟨o,2*m-2,m-1⟩) :
    (∀ t, t < m → walk (m*m+t) = ⟨frame o (if m%2 = 0 then (-1:ℤ) else 1) (-1,t),2*m-1,t⟩) ∧
    (∀ t, t ≤ m → walk (m*m+m+t) = ⟨frame o (if m%2 = 0 then (-1:ℤ) else 1) ((t:ℤ)-1,m),2*m,t⟩) := by
  obtain ⟨hd₀,hd₁,hd₂⟩ := qK m hm
  have hl₀ : (2*m-2)/2+1 = m := by omega
  have hl₁ : (2*m-1)/2+1 = m := by omega
  have hl₂ : (2*m)/2+1 = m+1 := by omega
  have hstart : walk (m*m) = ⟨frame o (if m%2 = 0 then (-1:ℤ) else 1) (-1,0),2*m-1,0⟩ := by
    have hmul : 1 ≤ m*m := by exact Left.one_le_mul hm hm
    rw [show m*m = (m*m-1)+1 by omega,walk,hw]
    unfold advance
    dsimp only
    rw [q0 (by omega)]
    apply qL
    · apply Prod.ext <;> dsimp [frame] <;> rw [hd₀] <;> dsimp <;> ring
    · dsimp; omega
    · rfl
  have hcol : ∀ t, t < m → walk (m*m+t) = ⟨frame o (if m%2 = 0 then (-1:ℤ) else 1) (-1,t),2*m-1,t⟩ := by
    intro t ht
    have he := qM (m*m) (2*m-1) 0 t (frame o (if m%2 = 0 then (-1:ℤ) else 1) (-1,0)) hstart (by rw [hl₁]; omega)
    rw [hd₁] at he
    rw [he]
    apply qL
    · apply Prod.ext <;> dsimp [frame] <;> ring
    · rfl
    · dsimp; omega
  have hrowstart : walk (m*m+m) = ⟨frame o (if m%2 = 0 then (-1:ℤ) else 1) (-1,m),2*m,0⟩ := by
    have he := qN (m*m) (2*m-1) (frame o (if m%2 = 0 then (-1:ℤ) else 1) (-1,0)) hstart
    rw [hl₁,hd₁] at he
    rw [he]
    apply qL
    · apply Prod.ext <;> dsimp [frame] <;> ring
    · dsimp; omega
    · rfl
  refine ⟨hcol,?_⟩
  intro t ht
  have he := qM (m*m+m) (2*m) 0 t (frame o (if m%2 = 0 then (-1:ℤ) else 1) (-1,m)) hrowstart (by rw [hl₂]; omega)
  rw [hd₂] at he
  rw [he]
  apply qL
  · apply Prod.ext <;> dsimp [frame] <;> ring
  · rfl
  · dsimp; omega

private theorem qP (m : ℕ) (hm : 1 ≤ m) (o : ℤ × ℤ)
    (hw : walk (m*m-1) = ⟨o,2*m-2,m-1⟩)
    (hD : diagram (m*m) = box m m o (if m%2 = 0 then (-1:ℤ) else 1)) :
    (∀ t, t ≤ m → diagram (m*m+t) = qt m t o (if m%2 = 0 then (-1:ℤ) else 1)) ∧
    (∀ t, t ≤ m+1 → diagram (m*m+m+t) = qu m t o (if m%2 = 0 then (-1:ℤ) else 1)) := by
  obtain ⟨hc,hr⟩ := qO m hm o hw
  have hcol : ∀ t, t ≤ m → diagram (m*m+t) = qt m t o (if m%2 = 0 then (-1:ℤ) else 1) := by
    intro t
    induction t with
    | zero => simpa [qt,box] using hD
    | succ t ih =>
      intro ht
      rw [show m*m+(t+1) = (m*m+t)+1 by omega,qd.2,hc t (by omega),ih (by omega)]
      exact qy m t o (if m%2 = 0 then (-1:ℤ) else 1)
  have hend : diagram (m*m+m) = box (m+1) m (frame o (if m%2 = 0 then (-1:ℤ) else 1) (-1,0)) (if m%2 = 0 then (-1:ℤ) else 1) := by
    rw [hcol m (by rfl),qt,qq m m o (qI m)]
  refine ⟨hcol,?_⟩
  intro t
  induction t with
  | zero => simpa [qu,box] using hend
  | succ t ih =>
    intro ht
    rw [show m*m+m+(t+1) = (m*m+m+t)+1 by omega,qd.2,hr t (by omega),ih (by omega)]
    exact qz m t o (if m%2 = 0 then (-1:ℤ) else 1)

private theorem qQ (m : ℕ) (o : ℤ × ℤ) :
    qu m (m+1) o (if m%2 = 0 then (-1:ℤ) else 1) =
      box (m+1) (m+1) (frame o (if m%2 = 0 then (-1:ℤ) else 1) ((m:ℤ)-1,m)) (if (m+1)%2 = 0 then (-1:ℤ) else 1) := by
  have he : frame o (if m%2 = 0 then (-1:ℤ) else 1) (-1,m) = frame (frame o (if m%2 = 0 then (-1:ℤ) else 1) (-1,0)) (if m%2 = 0 then (-1:ℤ) else 1) (0,m) := by
    rw [qv]; simp
  rw [qu,he,qr _ _ _ (qI m),qs _ _ (qI m),qJ]
  congr 1
  rw [qv]
  push_cast
  congr 1 <;> simp <;> omega

private theorem qR (m : ℕ) (hm : 1 ≤ m) :
    walk (m*m-1) = ⟨qH m,2*m-2,m-1⟩ ∧
    diagram (m*m) = box m m (qH m) (if m%2 = 0 then (-1:ℤ) else 1) := by
  induction m,hm using Nat.le_induction with
  | base =>
    constructor
    · rfl
    · simp [diagram,qH,walk,box,show Finset.Ico (0:ℤ) 1 = {0} from Finset.val_eq_singleton_iff.mp rfl,frame]
  | succ m hm ih =>
    have hc : qH (m+1) = frame (qH m) (if m%2 = 0 then (-1:ℤ) else 1) ((m:ℤ)-1,m) := by
      simp [qH,show m ≠ 0 by omega]
    obtain ⟨_,hr⟩ := qO m hm (qH m) ih.1
    obtain ⟨_,hR⟩ := qP m hm (qH m) ih.1 ih.2
    have ht₁ : (m+1)*(m+1)-1 = m*m+m+m := by
      have he : (m+1)*(m+1) = (m*m+m+m)+1 := by exact Nat.succ_mul_succ m m
      omega
    have ht₂ : (m+1)*(m+1) = m*m+m+(m+1) := by exact Nat.succ_mul_succ m m
    constructor
    · rw [ht₁,hr m (by rfl),hc]
      congr 1 <;> omega
    · rw [ht₂,hR (m+1) (by rfl),qQ,hc]

open Finset

private theorem qS (a : ℕ → ℕ) (ha : IsSourceSequence a) (m j : ℕ)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hj' : j ≤ m) :
    (a (m*m+j) : ℤ) = (hookSum (diagram (m*m+j)) : ℤ) -
      (hookSum (diagram (m*m+j-1)) : ℤ) := by
  have hp : trianglePrefix (2*m-1) = m*m := by
    have he := q6 (m-1)
    have hk : 2*(m-1)+1 = 2*m-1 := by omega
    rw [hk] at he
    convert he using 1 <;> congr 1 <;> omega
  have he := ha (2*m) (by omega) j hj (by omega)
  rw [hp] at he
  have he' : triangleEntry (2*m) j = m+j := by unfold triangleEntry; omega
  rw [he'] at he
  obtain ⟨hw,hD⟩ := qR m hm
  obtain ⟨hcol,_⟩ := qP m hm (qH m) hw hD
  have hinc := qF m (j-1) (by omega) (qH m) (qI m)
  have hn : m*m+j-1 = m*m+(j-1) := by exact Nat.add_sub_assoc hj (m * m)
  rw [show j-1+1 = j by omega, ← hcol j hj', ← hcol (j-1) (by omega)] at hinc
  rw [he,hn]
  omega

private theorem qT (a : ℕ → ℕ) (ha : IsSourceSequence a) (m j : ℕ)
    (hj : 1 ≤ j) (hj' : j ≤ m+1) :
    (a (m*m+m+j) : ℤ) = (hookSum (diagram (m*m+m+j)) : ℤ) -
      (hookSum (diagram (m*m+m+j-1)) : ℤ) := by
  have he := ha (2*m+1) (by omega) j hj (by omega)
  rw [show 2*m+1-1 = 2*m by omega,q5] at he
  have he' : triangleEntry (2*m+1) j = m+j := by unfold triangleEntry; omega
  rw [he'] at he
  by_cases hm : m=0
  · subst m
    have hj₁ : j=1 := by exact Eq.symm (Nat.le_antisymm hj hj')
    subst j
    norm_num [diagram,walk,hookSum,hookLength] at *
    exact_mod_cast he
  · have hm' : 1 ≤ m := by exact Nat.one_le_iff_ne_zero.mpr hm
    obtain ⟨hw,hD⟩ := qR m hm'
    obtain ⟨_,hrow⟩ := qP m hm' (qH m) hw hD
    have hinc := qG m (j-1) (by omega) (qH m) (qI m)
    have hn : m*m+m+j-1 = m*m+m+(j-1) := by exact Nat.add_sub_assoc hj (m * m + m)
    rw [show j-1+1 = j by omega, ← hrow j hj', ← hrow (j-1) (by omega)] at hinc
    rw [he,hn]
    omega

theorem result : D5.S3.Combinatorics.Polyomino.IrwinA138099HookSum.claim := by
  refine ⟨⟨qa,qb⟩,⟨diagram,qd⟩,?_⟩
  intro a T ha hT n hn
  rw [qe T hT n,qe T hT (n-1)]
  obtain ⟨k,j,hk,hj,hj',hnj⟩ := qc n hn
  by_cases he : k%2=0
  · let m := k/2
    have hkm : k=2*m := by dsimp [m]; omega
    have hm : 1 ≤ m := by omega
    have hp : trianglePrefix (k-1) = m*m := by
      rw [hkm]
      have he := q6 (m-1)
      rw [show 2*(m-1)+1 = 2*m-1 by omega] at he
      convert he using 1 <;> congr 1 <;> omega
    rw [hp] at hnj
    rw [hnj]
    apply qS a ha m j hm hj
    omega
  · let m := k/2
    have hkm : k=2*m+1 := by dsimp [m]; omega
    have hp : trianglePrefix (k-1) = m*m+m := by
      rw [hkm,show 2*m+1-1 = 2*m by omega,q5]
    rw [hp] at hnj
    rw [hnj]
    apply qT a ha m j hj
    omega

end D5.S3.Combinatorics.Polyomino.IrwinA138099HookSum

end

namespace OMA.P_oeis_a138099

open D5.S3.Combinatorics.Polyomino.IrwinA138099HookSum in
def conv (s : WalkState) : OMA.S_oeis_a138099.WalkState := ⟨s.cell, s.leg, s.used⟩

open D5.S3.Combinatorics.Polyomino.IrwinA138099HookSum in
theorem qU : ∀ n, OMA.S_oeis_a138099.walk n = conv (walk n)
  | 0 => rfl
  | n + 1 => by
      rw [OMA.S_oeis_a138099.walk, walk, qU n]
      unfold OMA.S_oeis_a138099.advance advance conv
      dsimp only
      split <;> rfl

open D5.S3.Combinatorics.Polyomino.IrwinA138099HookSum in
theorem spiral_iff (T : ℕ → Finset (ℤ × ℤ)) :
    OMA.S_oeis_a138099.IsSourceSpiral T ↔ IsSourceSpiral T := by
  unfold OMA.S_oeis_a138099.IsSourceSpiral IsSourceSpiral
  simp only [qU, conv]

end OMA.P_oeis_a138099

theorem OMA.solution : type_of% @OMA.S_oeis_a138099.main := by
  obtain ⟨⟨a, ha⟩, ⟨T, hT⟩, h⟩ := D5.S3.Combinatorics.Polyomino.IrwinA138099HookSum.result
  refine ⟨⟨a, ha⟩, ⟨T, (OMA.P_oeis_a138099.spiral_iff T).2 hT⟩, ?_⟩
  intro a T ha hT n hn
  exact h a T ha ((OMA.P_oeis_a138099.spiral_iff T).1 hT) n hn
