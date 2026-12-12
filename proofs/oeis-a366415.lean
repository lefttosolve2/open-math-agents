import OMAStatements.S_oeis_a366415

namespace OMA.S_oeis_a366415

def tot {α : Type} (g : α → ℕ) (s : List α) := (s.map g).sum
def ar (t : Arch) := (kids t).length
def shallow (f : Forest) := tot ar f

def massF : Forest → ℕ
  | [] => 0
  | .wrap g :: s => 1 + massF g + massF s

def deep (f : Forest) := tot (fun t => tot (fun u => massF (kids u)) (kids t)) f
def maxRow (n : ℕ) := (generation n).filter (fun f => f.length = n / 2 + 1)
def nearRow (n : ℕ) := (generation n).filter (fun f => f.length = n / 2)
def M (n : ℕ) := (maxRow n).length
def N (n : ℕ) := (nearRow n).length
def Z (n : ℕ) := tot deep (nearRow n)
def ends (g : ℕ → ℕ) (f : Forest) := g (ar f.head!) + g (ar f.getLast!)

def tri : ℕ → ℕ
  | 0 => 1
  | p + 1 => tri p + p + 2

def A (n : ℕ) := tot (ends id) (maxRow n)
def B (n : ℕ) := tot (ends tri) (maxRow n)

@[simp] theorem tot_nil {α} (g : α → ℕ) : tot g [] = 0 := rfl
@[simp] theorem tot_cons {α} (g : α → ℕ) (a : α) (s : List α) : tot g (a :: s) = g a + tot g s := rfl
@[simp] theorem tot_append {α} (g : α → ℕ) (l r : List α) : tot g (l ++ r) = tot g l + tot g r := by simp [tot]
@[simp] theorem tot_map {α β} (g : β → ℕ) (q : α → β) (l : List α) :
    tot g (l.map q) = tot (fun t => g (q t)) l := by simp [tot, List.map_map, Function.comp_def]
@[simp] theorem tot_reverse {α} (g : α → ℕ) (l : List α) : tot g l.reverse = tot g l := by simp [tot]
@[simp] theorem shallow_nil : shallow [] = 0 := rfl
@[simp] theorem shallow_cons (t : Arch) (f : Forest) : shallow (t :: f) = ar t + shallow f := rfl
@[simp] theorem shallow_append (f g : Forest) : shallow (f ++ g) = shallow f + shallow g := tot_append _ _ _
@[simp] theorem shallow_reverse (f : Forest) : shallow f.reverse = shallow f := by simp [shallow]
@[simp] theorem deep_reverse (f : Forest) : deep f.reverse = deep f := by simp [deep]
@[simp] theorem ar_wrap (f : Forest) : ar (.wrap f) = f.length := rfl
@[simp] theorem kids_wrap (f : Forest) : kids (.wrap f) = f := rfl
@[simp] theorem getLast!_concat (l : Forest) (a : Arch) : (l ++ [a]).getLast! = a := by
  rw [List.getLast!_eq_getLast?_getD, List.getLast?_concat]; rfl
@[simp] theorem getLast!_cons_append (x : Arch) (l : Forest) (a : Arch) :
    (x :: (l ++ [a])).getLast! = a := getLast!_concat (x :: l) a
@[simp] theorem getLast!_reverse (f : Forest) : f.reverse.getLast! = f.head! := by cases f <;> simp

theorem tot_flat {α β} (g : β → ℕ) (q : α → List β) (l : List α) :
    tot g (l.flatMap q) = tot (fun t => tot g (q t)) l := by
  induction l with | nil => rfl | cons _ _ ih => simp [tot] at *; exact ih

theorem tot_congr {α} {g q : α → ℕ} {l : List α} (h : ∀ t ∈ l, g t = q t) :
    tot g l = tot q l := by rw [tot, tot, List.map_congr_left h]

theorem tot_add {α} (g q : α → ℕ) (l : List α) :
    tot (fun x => g x + q x) l = tot g l + tot q l := by
  induction l with | nil => rfl | cons _ _ ih => simp only [tot_cons, ih]; omega

theorem tot_ends (g : ℕ → ℕ) (l : List Forest) :
    tot (ends g) l = tot (fun f => g (ar f.head!)) l + tot (fun f => g (ar f.getLast!)) l := tot_add _ _ _

theorem tot_filter {α} (g : α → ℕ) (p : α → Bool) (l : List α) :
    tot g (l.filter p) = tot (fun t => if p t then g t else 0) l := by
  induction l with | nil => rfl | cons a l ih => cases h : p a <;> simp [h, tot] at * <;> omega

theorem tot_const {α} (v : ℕ) (l : List α) : tot (fun _ => v) l = v * l.length := by
  induction l with | nil => simp | cons _ _ ih => simp only [tot_cons, List.length_cons, ih]; ring

theorem tot_eq_zero {α} {g : α → ℕ} {l : List α} : tot g l = 0 ↔ ∀ x ∈ l, g x = 0 := by
  induction l <;> simp [*]

theorem mass_append (f g : Forest) : massF (f ++ g) = massF f + massF g := by
  induction f with | nil => simp [massF] | cons t f ih => cases t; simp [massF, ih]; omega

theorem mass_1 (f : Forest) : massF f = f.length + tot (fun a => massF (kids a)) f := by
  induction f with | nil => simp [massF] | cons a f ih => cases a; simp [massF, ih]; omega

theorem mass_2 (f : Forest) : massF f = f.length + shallow f + deep f := by
  rw [mass_1]
  suffices tot (fun a => massF (kids a)) f = shallow f + deep f by omega
  induction f with | nil => rfl | cons a f ih => have := mass_1 (kids a); simp only [shallow, deep, tot_cons, ar] at *; omega

theorem cut_eq {α : Type} {f l r : List α} {t : α} (h : (l, t, r) ∈ cuts f) : f = l ++ t :: r := by
  induction f generalizing l with
  | nil => simp [cuts] at h
  | cons a f ih =>
    rcases List.mem_cons.mp h with h | h
    · cases h; rfl
    · obtain ⟨⟨_, _, _⟩, hm, eq⟩ := List.mem_map.mp h; cases eq; simp [ih hm]

inductive Occ : ℕ → Forest → Arch → Prop
  | root {f t} : t ∈ f → Occ 1 f t
  | under {f d t u} : u ∈ f → Occ d (kids u) t → Occ (d + 1) f t

theorem occ_mono {d f g t} (h : Occ d f t) (hfg : ∀ v ∈ f, v ∈ g) : Occ d g t := by
  cases h with | root ht => exact .root (hfg _ ht) | under hu hh => exact .under (hfg _ hu) hh

theorem gen_inv {n : ℕ} {f : Forest} (h : f ∈ generation n) :
    massF f = n ∧ 2 * f.length ≤ n + 2 ∧ ∀ d t, Occ d f t → 2 * ar t + d ≤ n := by
  induction n generalizing f with
  | zero => simp [generation] at h
  | succ n ih =>
    cases n with
    | zero =>
      simp [generation] at h; subst f
      refine ⟨by simp [massF], by decide, fun d t ht => ?_⟩
      cases ht with
      | root ht => simp at ht; subst t; decide
      | under ht hh => simp at ht; subst ht; cases hh <;> simp [kids] at *
    | succ n =>
      obtain ⟨g, hg, hf⟩ := List.mem_flatMap.mp h
      obtain ⟨⟨l, t, r⟩, hc, rfl⟩ := List.mem_map.mp hf
      have rebuild := cut_eq hc
      obtain ⟨hm, len, inv⟩ := ih hg
      have tg : t ∈ g := by simp [rebuild]
      rw [rebuild, List.length_append, List.length_cons] at len
      refine ⟨by rw [rebuild] at hm; cases t; simp [split, massF, mass_append] at hm ⊢; omega,
        by have := inv 1 t (.root tg); simp [split, ar] at *; omega, fun d u hh => ?_⟩
      cases hh with
      | root hu => simp [split] at hu; rcases hu with rfl | hu | rfl <;>
          [simp; (have := inv 2 u (.under tg (.root hu))); simp] <;> omega
      | under hu hh => simp [split] at hu; rcases hu with rfl | hu | rfl <;>
          [(have := inv _ _ (occ_mono hh fun _ ha => by simp at ha; simp [rebuild, ha]));
           (have := inv _ _ (.under tg (.under hu hh)));
           (have := inv _ _ (occ_mono hh fun _ ha => by simp at ha; simp [rebuild, ha]))] <;> omega

abbrev CF := Forest → Arch → Forest → ℕ
def cs (q : CF) (f : Forest) := tot (fun p => q p.1 p.2.1 p.2.2) (cuts f)

@[simp] theorem cs_nil (q : CF) : cs q [] = 0 := rfl
theorem cs_cons (q : CF) (a : Arch) (s : Forest) :
    cs q (a :: s) = q [] a s + cs (fun l t r => q (a :: l) t r) s := by simp [cs, cuts]

theorem cs_snoc (q : CF) (s : Forest) (a : Arch) :
    cs q (s ++ [a]) = cs (fun l t r => q l t (r ++ [a])) s + q s a [] := by
  induction s generalizing q with | nil => simp [cs_cons] | cons t s ih => rw [List.cons_append, cs_cons, cs_cons, ih]; omega

theorem cs_rev (q : CF) (f : Forest) :
    cs (fun l t r => q r.reverse t l.reverse) f = cs q f.reverse := by
  induction f generalizing q with
  | nil => rfl
  | cons a s ih =>
    rw [List.reverse_cons, cs_snoc, cs_cons, ← ih (fun l t r => q l t (r ++ [a]))]; simp [Nat.add_comm]

theorem cs_congr {f : Forest} {a b : CF} (h : ∀ l t r, f = l ++ t :: r → a l t r = b l t r) :
    cs a f = cs b f := tot_congr fun ⟨_, _, _⟩ hp => h _ _ _ (cut_eq hp)

theorem cs_add (f : Forest) (a b : CF) :
    cs (fun l t r => a l t r + b l t r) f = cs a f + cs b f := tot_add _ _ _

theorem cs_focus (f : Forest) (g : Arch → ℕ) : cs (fun _ t _ => g t) f = tot g f := by
  induction f <;> simp [cs_cons, *]

theorem cs_both (q : CF) (a b : Arch) (mid : Forest) :
    cs q (a :: (mid ++ [b])) =
      q [] a (mid ++ [b]) + cs (fun l t r => q (a :: l) t (r ++ [b])) mid + q (a :: mid) b [] := by
  rw [cs_cons, cs_snoc]; omega

theorem cs_hit (q : CF) (l r : Forest) (a : Arch) :
    cs (fun u x v => if u.length = l.length then q u x v else 0) (l ++ a :: r) = q l a r := by
  induction l generalizing q with
  | nil => rw [List.nil_append, cs_cons]; simp [cs_focus, tot_const]
  | cons b l ih => rw [List.cons_append, cs_cons]; simp [ih (fun u x v => q (b :: u) x v)]

theorem cs_eq2 {q : CF} {k : ℕ} {f : Forest} {v₁ v₂ : ℕ} (hle : f.length ≤ k + 2)
    (h1 : ∀ l a, f = l ++ [a] → l.length = k → q l a [] = v₁)
    (h2 : ∀ l a v, f = l ++ [a, v] → l.length = k → q l a [v] = v₂) :
    cs (fun l t r => if l.length = k then q l t r else 0) f =
      if f.length = k + 1 then v₁ else if f.length = k + 2 then v₂ else 0 := by
  by_cases c1 : f.length = k + 1
  · cases f using List.reverseRecOn with
    | nil => simp at c1
    | append_singleton l a =>
      have hl : l.length = k := by simp at c1; omega
      rw [if_pos c1, ← hl, cs_hit, h1 l a rfl hl]
  · by_cases c2 : f.length = k + 2
    · cases f using List.reverseRecOn with
      | nil => simp at c2
      | append_singleton s v =>
        cases s using List.reverseRecOn with
        | nil => simp at c2
        | append_singleton l a =>
          have hl : l.length = k := by simp at c2; omega
          rw [if_neg c1, if_pos c2, List.append_assoc, show [a] ++ [v] = [a, v] from rfl, ← hl, cs_hit, h2 l a v (by simp) hl]
    · rw [if_neg c1, if_neg c2]
      exact tot_eq_zero.mpr fun ⟨l, _, _⟩ hc => by
        have := congrArg List.length (cut_eq hc); simp at this; simp [show l.length ≠ k by omega]

theorem cs_eq1 {q : CF} {k : ℕ} {f : Forest} {v : ℕ} (hle : f.length ≤ k + 1)
    (hv : ∀ l a, f = l ++ [a] → l.length = k → q l a [] = v) :
    cs (fun l t r => if l.length = k then q l t r else 0) f = if f.length = k + 1 then v else 0 := by
  have h := cs_eq2 (v₂ := 0) (by omega) hv fun _ _ _ eq _ => by simp [eq] at hle; omega
  rw [h]; split_ifs <;> omega

theorem cs_indexL (g : ℕ → ℕ) (f : Forest) :
    cs (fun l _ _ => g l.length) f = tot g (List.range f.length) := by
  induction f using List.reverseRecOn with
  | nil => rfl
  | append_singleton f a ih => rw [cs_snoc, ih]; simp [List.range_succ]

theorem tot_children (q : Forest → ℕ) (f : Forest) :
    tot q (children f) = cs (fun l t r => q (split (l, t, r))) f := by simp [children, cs]

theorem two_gen (g : Forest → ℕ) (p : ℕ) (hp : 1 ≤ p) :
    tot g (generation (p + 2)) = tot (fun f => tot g ((children f).flatMap children)) (generation p) := by
  cases p with | zero => omega | succ p => simp [generation, List.flatMap_assoc, tot_flat]

def headRes (l : Forest) (t : Arch) (r : Forest) : Forest := .wrap [] :: (l ++ [.wrap (kids t ++ [.wrap r])])
def tailRes (l : Forest) (t : Arch) (r : Forest) : Forest := .wrap (.wrap l :: kids t) :: (r ++ [.wrap []])

theorem two_split_gen (q : Forest → ℕ) (f : Forest) :
    tot q ((children f).flatMap children) =
      cs (fun l t r => q (headRes l t r)) f + cs (fun l t r => q (tailRes l t r)) f +
      cs (fun l t r => cs (fun a u b => q (split (.wrap l :: a, u, b ++ [.wrap r]))) (kids t)) f := by
  rw [tot_flat, tot_children, ← cs_add, ← cs_add]
  refine cs_congr fun l t r _ => ?_
  rw [tot_children]; change cs _ (.wrap l :: (kids t ++ [.wrap r])) = _
  rw [cs_both]; change q (headRes l t r) + _ + q (tailRes l t r) = _; omega

theorem max_step (t : ℕ) (ht : 2 ≤ t) (F G₁ G₂ : Forest → ℕ)
    (hL : ∀ l a, F (headRes l a []) = G₁ (l ++ [a]))
    (hR : ∀ a r, F (tailRes [] a r) = G₂ (a :: r)) :
    tot F (maxRow (t + 2)) = tot (fun f => G₁ f + G₂ f) (maxRow t) := by
  rw [maxRow, maxRow, tot_filter, tot_filter, two_gen _ t (by omega)]
  refine tot_congr fun f hf => ?_
  obtain ⟨_, hlen, hinv⟩ := gen_inv hf
  simp only [show (t + 2) / 2 + 1 = t / 2 + 2 by omega, decide_eq_true_eq]
  rw [two_split_gen]
  trans ((if f.length = t / 2 + 1 then G₁ f else 0) + (if f.length = t / 2 + 1 then G₂ f else 0) + 0)
  · congr 1
    · congr 1
      · rw [cs_congr (b := fun l a r => if l.length = t / 2 then F (headRes l a r) else 0) fun _ _ _ _ => by simp [headRes]]
        exact cs_eq1 (by omega) fun l a eq _ => by rw [eq]; exact hL l a
      · have h := cs_eq1 (q := fun l a r => F (tailRes r.reverse a l.reverse)) (k := t / 2) (f := f.reverse) (v := G₂ f)
          (by simp; omega) fun l a eq _ => by rw [show f = a :: l.reverse by simpa using congrArg List.reverse eq]; exact hR a l.reverse
        rw [← cs_rev, List.length_reverse] at h
        rw [← h]; exact cs_congr fun _ _ _ _ => by simp [tailRes]
    · exact tot_eq_zero.mpr fun ⟨_, a, _⟩ hc => tot_eq_zero.mpr fun ⟨_, u, _⟩ hc' => by
        have := hinv 2 u (.under (u := a) (by rw [cut_eq hc]; simp) (.root (by rw [cut_eq hc']; simp)))
        simp [split, ar] at this ⊢; omega
  · split_ifs <;> omega

theorem max_ends_step (t : ℕ) (ht : 2 ≤ t) (g : ℕ → ℕ) :
    tot (ends g) (maxRow (t + 2)) = tot (ends (fun p => g (p + 1) + g 0)) (maxRow t) := by
  rw [max_step t ht (ends g) (fun f => g 0 + g (ar f.getLast! + 1)) (fun f => g (ar f.head! + 1) + g 0)
    (fun _ _ => by simp [-List.getLast!_eq_getLast?_getD, ends, headRes, ar])
    (fun _ _ => by simp [-List.getLast!_eq_getLast?_getD, ends, tailRes, ar])]
  exact tot_congr fun _ _ => by simp [ends]; omega

theorem max_deep_zero (t : ℕ) (ht : 2 ≤ t) : tot deep (maxRow t) = 0 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    obtain rfl | rfl | h4 : t = 2 ∨ t = 3 ∨ 4 ≤ t := by omega
    · simp [maxRow, generation, children, cuts, split, kids, deep]
    · simp [maxRow, generation, children, cuts, split, kids, deep, massF]
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
    rw [max_step s (by omega) deep deep deep (fun l a => by simp [headRes, deep, massF])
      (fun a r => by simp [tailRes, deep, massF]), tot_add, ih s (by omega) (by omega)]

theorem max_deep_eq {t : ℕ} {f : Forest} (ht : 2 ≤ t) (hf : f ∈ generation t)
    (hl : f.length = t / 2 + 1) : deep f = 0 :=
  tot_eq_zero.mp (max_deep_zero t ht) f (List.mem_filter.mpr ⟨hf, by simpa using hl⟩)

def obs (p : ℕ) (w : ℕ → ℕ) (f : Forest) := if f.length = p / 2 + 2 then w (p + 2 - p / 2 - shallow f) else 0
def wingL (p : ℕ) (w : ℕ → ℕ) : CF := fun l t _ =>
  if l.length = p / 2 then w (p + 2 - p / 2 - (shallow l + ar t + 1)) else 0
def marked (p : ℕ) (w : ℕ → ℕ) (q : ℕ) (t : Arch) :=
  if ar t = p / 2 then w (p + 2 - p / 2 - (q + 1 + shallow (kids t))) else 0
def interior (p : ℕ) (w : ℕ → ℕ) (f : Forest) := tot (fun t => tot (marked p w (ar t)) (kids t)) f
def blockCost (p : ℕ) (w : ℕ → ℕ) (s : Forest) := tot (marked p w s.length) s
def endCost (p : ℕ) (w : ℕ → ℕ) (q : ℕ) (a : Arch) := tot (fun i => marked p w (i + 1) a) (List.range (q + 1))
def bonus (w : ℕ → ℕ) (q : ℕ) := tot (fun i => w (q + 1 - i)) (List.range (q + 1))

theorem two_split_obs (p : ℕ) (w : ℕ → ℕ) (f : Forest) :
    tot (obs p w) ((children f).flatMap children) =
      cs (wingL p w) f + cs (wingL p w) f.reverse + interior p w f := by
  rw [two_split_gen]; congr 1
  · congr 1
    · exact cs_congr fun _ _ _ _ => by simp [obs, wingL, headRes, ar, Nat.add_assoc]
    · rw [← cs_rev]; exact cs_congr fun _ _ _ _ => by simp [obs, wingL, tailRes, ar]; split_ifs <;> [congr 1; rfl]; omega
  · rw [interior, ← cs_focus]; refine cs_congr fun _ t _ _ => ?_
    rw [← cs_focus]; refine cs_congr fun a u b eq => ?_
    have hl := congrArg List.length eq; simp at hl
    by_cases h1 : ar u = p / 2 <;> simp [obs, marked, split, ar] at h1 ⊢
    · simp only [h1, if_true]; congr 1; omega
    · simp only [h1, if_false]

theorem wingL_val (p : ℕ) (w : ℕ → ℕ) (f : Forest)
    (hlen : f.length ≤ p / 2 + 2) (hmas : f.length + shallow f + deep f = p + 2)
    (hdeep : f.length = p / 2 + 2 → deep f = 0) :
    cs (wingL p w) f =
      if f.length = p / 2 + 1 then w (deep f)
      else if f.length = p / 2 + 2 then w (ar f.getLast! + 1) else 0 :=
  cs_eq2 hlen
    (fun l a eq hl => by subst eq; simp at hmas; congr 1; omega)
    (fun l a v eq hl => by
      subst eq; have hd := hdeep (by simp [hl])
      simp at hmas; rw [show l ++ [a, v] = (l ++ [a]) ++ [v] by simp, getLast!_concat]; congr 1; omega)

theorem isolated_left (p : ℕ) (w : ℕ → ℕ) (a b : Arch) (s : Forest) (small : ∀ t ∈ s, ar t ≠ p / 2) :
    cs (fun l _ _ => blockCost p w l) (a :: (s ++ [b])) = endCost p w s.length a := by
  have van : ∀ l : Forest, ∀ q, (∀ t ∈ l, t ∈ s) → tot (marked p w q) l = 0 := fun l q hl =>
    tot_eq_zero.mpr fun t ht => by simp [marked, small t (hl t ht)]
  rw [cs_both, cs_congr (b := fun l _ _ => marked p w (l.length + 1) a) fun l _ _ eq =>
    by simp [blockCost, van l (l.length + 1) fun u hu => by simp [eq, hu]], cs_indexL (fun i => marked p w (i + 1) a)]
  simp [endCost, List.range_succ, blockCost, van s (s.length + 1) fun _ h => h]

theorem endCost_left (p : ℕ) (w : ℕ → ℕ) (f : Forest)
    (hlen : f.length ≤ p / 2 + 1) (hmas : f.length + shallow f + deep f = p)
    (hdeep : f.length = p / 2 + 1 → deep f = 0) :
    cs (fun l t _ => endCost p w (ar t) (.wrap l)) f =
      if f.length = p / 2 + 1 then bonus w (ar f.getLast!) else 0 := by
  rw [cs_congr fun l t _ _ => show endCost p w (ar t) (.wrap l) =
      if l.length = p / 2 then endCost p w (ar t) (.wrap l) else 0 by
        split_ifs with h <;> [rfl; simp [endCost, marked, h, tot_const]]]
  exact cs_eq1 hlen fun l a eq hl => by
    subst eq; have hd := hdeep (by simp [hl])
    simp at hmas; simp only [getLast!_concat, endCost, bonus]
    refine tot_congr fun i hi => ?_
    simp only [List.mem_range] at hi; simp only [marked, ar_wrap, hl, if_true, kids_wrap]
    congr 1; omega

theorem delayed (p : ℕ) (hp : 2 ≤ p) (w : ℕ → ℕ) (f : Forest) (hf : f ∈ generation p) :
    tot (interior p w) ((children f).flatMap children) =
      if f.length = p / 2 + 1 then ends (bonus w) f else 0 := by
  obtain ⟨hmas, hlen, hinv⟩ := gen_inv hf; rw [mass_2] at hmas; rw [tot_flat, tot_children]
  trans (cs (fun l t _ => endCost p w (ar t) (.wrap l)) f + cs (fun l t _ => endCost p w (ar t) (.wrap l)) f.reverse)
  · rw [← cs_rev, ← cs_add]; refine tot_congr fun ⟨l, t, r⟩ hc => ?_
    dsimp only
    have hs : split (l, t, r) ∈ generation (p + 1) := by
      cases p with | zero => omega | succ p => exact List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨(l, t, r), hc, rfl⟩⟩
    have hinh : tot (interior p w) (children (split (l, t, r))) =
        cs (fun a _ _ => blockCost p w a) (split (l, t, r)) + cs (fun a _ _ => blockCost p w a) (split (l, t, r)).reverse := by
      rw [tot_children, ← cs_rev, ← cs_add]; refine cs_congr fun a x b eq => ?_
      have hm : interior p w (kids x) = 0 :=
        tot_eq_zero.mpr fun v hv => tot_eq_zero.mpr fun u hu => by
          have := (gen_inv hs).2.2 3 u (.under (by simp [eq]) (.under hv (.root hu)))
          simp [marked, show ar u ≠ p / 2 by omega]
      simp only [interior, split, tot_cons, tot_append, ar_wrap, kids_wrap, tot_nil, blockCost,
        List.length_reverse, tot_reverse] at hm ⊢; omega
    have hsm : ∀ u ∈ kids t, ar u ≠ p / 2 := fun u hu => by
      have := hinv 2 u (.under (by rw [cut_eq hc]; simp) (.root hu)); omega
    rw [hinh, show (split (l, t, r)).reverse = .wrap r :: ((kids t).reverse ++ [.wrap l]) by simp [split],
      split, isolated_left p w (.wrap l) (.wrap r) (kids t) hsm,
      isolated_left p w (.wrap r) (.wrap l) (kids t).reverse fun u hu => hsm u (List.mem_reverse.mp hu)]
    simp [ar, endCost, marked]; rfl
  · rw [endCost_left p w f (by omega) hmas (max_deep_eq hp hf),
      endCost_left p w f.reverse (by simp; omega) (by simpa using hmas) (fun hl => by simpa using max_deep_eq hp hf (by simpa using hl))]
    simp only [List.length_reverse, getLast!_reverse, ends]; split_ifs <;> omega

theorem near_step (p : ℕ) (hp : 2 ≤ p) (w : ℕ → ℕ) :
    tot (fun f => w (deep f)) (nearRow (p + 4)) =
      2 * tot (fun f => w (deep f)) (nearRow (p + 2)) +
      tot (ends (fun v => w (v + 1))) (maxRow (p + 2)) +
      tot (ends (bonus w)) (maxRow p) := by
  trans tot (obs p w) (generation (p + 4))
  · rw [nearRow, tot_filter]; refine tot_congr fun f hf => ?_
    have := (mass_2 f).symm.trans (gen_inv hf).1
    simp only [show (p + 4) / 2 = p / 2 + 2 by omega, obs, decide_eq_true_eq]
    split_ifs <;> [congr 1; rfl]; omega
  rw [two_gen _ (p + 2) (by omega), tot_congr fun f _ => two_split_obs p w f, tot_add, tot_add]
  congr 1
  · rw [nearRow, maxRow, tot_filter, tot_filter, two_mul, ← tot_add, ← tot_add, ← tot_add]
    refine tot_congr fun f hf => ?_
    obtain ⟨hmas, hlen, _⟩ := gen_inv hf; rw [mass_2] at hmas
    have hd : f.length = p / 2 + 2 → deep f = 0 := fun h => max_deep_eq (by omega) hf (by omega)
    rw [wingL_val p w f (by omega) hmas hd,
      wingL_val p w f.reverse (by simp; omega) (by simpa using hmas) (fun h => by simpa using hd (by simpa using h))]
    simp only [show (p + 2) / 2 = p / 2 + 1 by omega, List.length_reverse, getLast!_reverse,
      deep_reverse, ends, decide_eq_true_eq]
    split_ifs <;> omega
  · rw [two_gen _ p (by omega), maxRow, tot_filter]
    exact tot_congr fun f hf => by simpa only [decide_eq_true_eq] using delayed p hp w f hf

theorem bonus_id (p : ℕ) : bonus id p = tri p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    unfold bonus at ih ⊢; rw [List.range_succ_eq_map, tot_cons, tot_map]
    simp only [id_eq, Nat.sub_zero, show ∀ i, p + 1 + 1 - (i + 1) = p + 1 - i from fun _ => by omega] at ih ⊢
    rw [ih, tri]; omega

theorem near_recurrences (p : ℕ) (hp : 2 ≤ p) :
    N (p + 4) = 2 * N (p + 2) + 2 * M (p + 2) + A p + 2 * M p ∧
    Z (p + 4) = 2 * Z (p + 2) + 2 * M (p + 2) + A (p + 2) + B p := by
  have one := near_step p hp (fun _ => 1)
  have ide := near_step p hp id
  simp only [tot_ends, bonus_id, id_eq, tot_add, tot_const, one_mul] at one ide
  simp only [bonus, tot_const, List.length_range, one_mul, tot_add] at one
  change tot deep (nearRow (p + 4)) = 2 * tot deep (nearRow (p + 2)) + _ + _ at ide
  unfold N M A Z B; simp only [tot_ends, id_eq] at *; omega

theorem generation_total (n : ℕ) : a n + Z n = (n + n / 2) * N n := by
  unfold a Z N; rw [← tot_const]
  change tot List.length ((nearRow n).flatMap children) + _ = _
  rw [tot_flat, ← tot_add]; refine tot_congr fun f hf => ?_
  obtain ⟨hg, hl⟩ := List.mem_filter.mp hf
  have := (mass_2 f).symm.trans (gen_inv hg).1
  have hlen : f.length = n / 2 := of_decide_eq_true hl
  have y : tot List.length (children f) = shallow f + 2 * f.length := by
    rw [tot_children, shallow, ← tot_const, ← tot_add, ← cs_focus]; exact cs_congr fun _ _ _ _ => by simp [split, ar]
  rw [y]; omega

theorem M_step (t : ℕ) (ht : 2 ≤ t) : M (t + 2) = 2 * M t := by
  have h := max_ends_step t ht fun _ => 1
  simp only [tot_ends, tot_const] at h; unfold M; omega

theorem max_closed (n : ℕ) (hn : 2 ≤ n) :
    M n = 2 ^ ((n - 1) / 2) ∧ A n + 2 = 2 * M n ∧ B n + n + 4 + n % 2 = 8 * M n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain rfl | rfl | hl : n = 2 ∨ n = 3 ∨ 4 ≤ n := by omega
    · decide +kernel
    · decide +kernel
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n - 2, by omega⟩
    obtain ⟨hm, ha, hb⟩ := ih t (by omega) (by omega)
    have hM := M_step t (by omega)
    have hA := max_ends_step t (by omega) id
    have hB := max_ends_step t (by omega) tri
    simp only [tot_ends, id_eq, tri, tot_add, tot_const, Nat.add_zero] at hA hB
    simp only [M, A, B, tot_ends, id_eq] at hm ha hb hM ⊢
    refine ⟨?_, by omega, by omega⟩
    rw [show (t + 2 - 1) / 2 = (t - 1) / 2 + 1 by omega, pow_succ, ← hm]; omega

theorem near_closed (n : ℕ) (hn : 4 ≤ n) :
    N n = (n - 4) * M n + 2 ∧ Z n + (4 - n % 2) * M n = 2 * N n + n + 2 + n % 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain rfl | rfl | hl : n = 4 ∨ n = 5 ∨ 6 ≤ n := by omega
    · have hZ := generation_total 4; simp only [show N 4 = 2 by decide +kernel, show a 4 = 10 by decide +kernel, show M 4 = 2 by decide +kernel] at hZ ⊢; exact ⟨by decide, by omega⟩
    · have hZ := generation_total 5; simp only [show N 5 = 6 by decide +kernel, show a 5 = 34 by decide +kernel, show M 5 = 4 by decide +kernel] at hZ ⊢; exact ⟨by decide, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 4 := ⟨n - 4, by omega⟩
    obtain ⟨hN', hZ'⟩ := ih (t + 2) (by omega) (by omega)
    obtain ⟨_, hAt, hBt⟩ := max_closed t (by omega)
    obtain ⟨_, hAt2, _⟩ := max_closed (t + 2) (by omega)
    have hM2 := M_step t (by omega); have hM4 := M_step (t + 2) (by omega)
    obtain ⟨hnr, hzr⟩ := near_recurrences t (by omega)
    constructor
    · rw [hnr, hN', hM4, show t + 4 - 4 = t by omega]
      nlinarith [show (t + 2 - 4 + 2) * M (t + 2) = t * M (t + 2) by congr 1; omega]
    · rw [hzr, hnr, hM4, show (t + 4) % 2 = t % 2 by omega]
      rw [show (t + 2) % 2 = t % 2 by omega] at hZ'
      rcases Nat.mod_two_eq_zero_or_one t with he | he <;> simp only [he] at hZ' hBt ⊢ <;> omega

theorem ford_exact (n : ℕ) (hn : 4 ≤ n) :
    a n + n + 2 + n % 2 = (n + n / 2 - 2) * ((n - 4) * 2 ^ ((n - 1) / 2) + 2) + (4 - n % 2) * 2 ^ ((n - 1) / 2) := by
  obtain ⟨hN, hZ⟩ := near_closed n hn
  have hM := (max_closed n (by omega)).1; have ch := generation_total n
  rw [show (n + n / 2) * N n = (n + n / 2 - 2) * N n + 2 * N n by rw [← Nat.add_mul]; congr 1; omega] at ch
  rw [← hM, ← hN]; omega

theorem ford_error (n : ℕ) (hn : 4 ≤ n) : |(a n : ℝ) / (b n : ℝ) - 3| ≤ 4 / (n / 2 : ℕ) := by
  obtain ⟨hN, hZ⟩ := near_closed n hn; have hM := (max_closed n (by omega)).1
  have hZN : (Z n : ℝ) ≤ 4 * N n := by
    exact_mod_cast (show Z n ≤ 4 * N n by
      have := Nat.mul_le_mul_left (2 * (n - 4) + 3) (hM ▸ Nat.le_self_pow (by omega) 2)
      have := Nat.mul_le_mul_right (M n) (show 3 ≤ 4 - n % 2 by omega)
      nlinarith [show n - 4 + 4 = n by omega, show n % 2 ≤ 1 by omega])
  have hch : (a n : ℝ) + Z n = (n + (n / 2 : ℕ)) * N n := by exact_mod_cast generation_total n
  have hK : (0 : ℝ) < (n / 2 : ℕ) := by exact_mod_cast (show 0 < n / 2 by omega)
  have hP : (0 : ℝ) < N n := by exact_mod_cast (show 0 < N n by omega)
  have hlo : (2 : ℝ) * (n / 2 : ℕ) ≤ n := by exact_mod_cast (show 2 * (n / 2) ≤ n by omega)
  have hhi : (n : ℝ) ≤ 2 * (n / 2 : ℕ) + 1 := by exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
  have hZ0 : (0 : ℝ) ≤ Z n := by positivity
  rw [show b n = N n * (n / 2) by rw [b, hN, hM], Nat.cast_mul, abs_le]
  constructor <;> [rw [le_sub_iff_add_le, le_div_iff₀ (mul_pos hP hK)]; rw [sub_le_iff_le_add, div_le_iff₀ (mul_pos hP hK)]] <;> (field_simp; nlinarith)

theorem ford_limit : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (b n : ℝ)) Filter.atTop (nhds 3) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨4, fun n hn => by simpa using ford_error n hn⟩) ?_
  exact Filter.Tendsto.const_div_atTop
    (tendsto_natCast_atTop_atTop.comp (Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0))) _

theorem no_repetitions (n : ℕ) : (generation n).Nodup := by
  have inj : Function.Injective split :=
    Function.LeftInverse.injective (g := fun f => (kids f.head!, .wrap f.tail.dropLast, kids f.getLast!))
      fun ⟨_, ⟨_⟩, _⟩ => by simp [-List.getLast!_eq_getLast?_getD, split]
  have nc : ∀ {α : Type} (s : List α), (cuts s).Nodup := fun s => by
    induction s with | nil => simp [cuts] | cons _ _ ih => exact List.nodup_cons.mpr ⟨by simp, ih.map fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by simpa using h⟩
  induction n with
  | zero => simp [generation]
  | succ n ih => cases n with
    | zero => simp [generation]
    | succ n =>
      rw [generation, List.nodup_flatMap]
      refine ⟨fun f _ => (nc f).map inj, ih.imp fun ne _ hf hg => ?_⟩
      obtain ⟨_, hx, rfl⟩ := List.mem_map.mp hf; obtain ⟨_, hy, eq⟩ := List.mem_map.mp hg
      exact ne ((cut_eq hx).trans (inj eq ▸ cut_eq hy).symm)

end OMA.S_oeis_a366415

theorem OMA.solution : type_of% @OMA.S_oeis_a366415.main :=
  ⟨S_oeis_a366415.ford_limit, S_oeis_a366415.ford_error,
   S_oeis_a366415.ford_exact, S_oeis_a366415.no_repetitions⟩
