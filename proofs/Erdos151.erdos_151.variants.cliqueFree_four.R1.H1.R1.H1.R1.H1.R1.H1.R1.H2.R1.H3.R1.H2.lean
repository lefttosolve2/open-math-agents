import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib
/-! e(3,7;20) >= 44 -/
namespace OMA_E151_H2
open Finset SimpleGraph
abbrev γ := List ℕ
abbrev δ := List
abbrev ε {α : Sort*} := @DecidableRel α α
abbrev ζ := DecidableEq
abbrev η := SimpleGraph
abbrev θ := Finset
abbrev κ := Bool
lemma μ {α : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p] {a} : a ∈ s.filter p → a ∈ s ∧ p a := mem_filter.mp
lemma ν {α : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p] {a} : a ∈ s ∧ p a → a ∈ s.filter p := mem_filter.mpr
lemma ξ {α : Type*} [DecidableEq α] {s t : Finset α} {a} : a ∈ s \ t → a ∈ s ∧ a ∉ t := mem_sdiff.mp
lemma ρ {α : Type*} [DecidableEq α] {s : Finset α} {a b} : a ∈ s.erase b → a ≠ b ∧ a ∈ s := mem_erase.mp
lemma σ {a b : Bool} : (a && b) = true → a = true ∧ b = true := Bool.and_eq_true_iff.mp
lemma τ : (!true) = false := rfl
lemma υ : (false = true) = False := Bool.false_eq_true
lemma φ {b : Bool} : (¬ b = false) = (b = true) := Bool.not_eq_false b
lemma χ {α : Type*} {l : List α} {p : α → Bool} : l.all p = true → ∀ x ∈ l, p x = true := List.all_eq_true.mp
lemma ψ {α : Type*} {l : List α} {p : α → Bool} : l.any p = true → ∃ x ∈ l, p x = true := List.any_eq_true.mp
lemma ω {α : Type*} [DecidableEq α] {a : α} {l : List α} : a ∈ l → a ∈ l.toFinset := List.mem_toFinset.mpr
lemma Γ {α : Type*} [DecidableEq α] {a : α} {l : List α} : a ∈ l.toFinset → a ∈ l := List.mem_toFinset.mp
lemma Δ {α β : Type*} {f : α → β} {b : β} {l : List α} : b ∈ l.map f → ∃ a ∈ l, f a = b := List.mem_map.mp
lemma Θ {α : Type*} {p : α → Bool} {a : α} {l : List α} : a ∈ l.filter p → a ∈ l ∧ p a = true := List.mem_filter.mp
lemma Λ {α : Type*} {a b : α} {l : List α} : a ∈ b :: l → a = b ∨ a ∈ l := List.mem_cons.mp
lemma Ξ {α : Type*} {a : α} {l : List α} : (a :: l).Nodup → a ∉ l ∧ l.Nodup := List.nodup_cons.mp
lemma Φ {α : Type*} {R : α → α → Prop} {a : α} {l : List α} : (a :: l).Pairwise R → (∀ b ∈ l, R a b) ∧ l.Pairwise R := List.pairwise_cons.mp
abbrev Ψ {α : Type*} := @List.replicate α
lemma Ω {α : Type*} [DecidableEq α] {l : List α} (h : l.Nodup) : l.toFinset.card = l.length := List.toFinset_card_of_nodup h
lemma À {α : Type*} {a : α} {l : List α} : (a :: l).length = l.length + 1 := rfl
lemma Á {α β : Type*} {f : α → β} {a : α} {l : List α} : (a :: l).map f = f a :: l.map f := rfl
abbrev Â {α β : Type*} := @Prod.fst α β
lemma Ã {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (h : a ∉ s) : (insert a s).card = s.card + 1 := card_insert_of_notMem h
lemma Ä {α : Type*} [DecidableEq α] {s t : Finset α} (h : s ⊆ t) : (t \ s).card + s.card = t.card := card_sdiff_add_card_eq_card h
lemma Å {ι β : Type*} [AddCommMonoid β] {s : Finset ι} {f g : ι → β} : ∑ x ∈ s, (f x + g x) = (∑ x ∈ s, f x) + ∑ x ∈ s, g x := sum_add_distrib
lemma Æ {p : Prop} [Decidable p] : decide p = true → p := of_decide_eq_true
lemma Ç {α : Type*} [BEq α] [LawfulBEq α] {a b : α} : (a == b) = true → a = b := beq_iff_eq.mp
lemma È {a b : ℕ} : Nat.ble a b = true → a ≤ b := Nat.ble_eq.mp
lemma É {ι β : Type*} [AddCommMonoid β] {s₁ s₂ : Finset ι} {f g : ι → β} (hs : s₁ = s₂) (h : ∀ x ∈ s₂, f x = g x) : ∑ x ∈ s₁, f x = ∑ x ∈ s₂, g x := sum_congr hs h
lemma Ê (a b : ℕ) : a • b = a * b := smul_eq_mul a b
lemma Ë {α : Type*} [DecidableEq α] {s : Finset α} {a : α} (h : a ∈ s) : (s.erase a).card = s.card - 1 := card_erase_of_mem h
lemma Ì {α β : Type*} {l : List α} {f g : α → β} (h : ∀ a ∈ l, f a = g a) : l.map f = l.map g := List.map_congr_left h
lemma Í {α : Type*} (p : α → Prop) [DecidablePred p] (s : Finset α) : s.filter p ⊆ s := filter_subset p s
abbrev Î {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] := G.neighborFinset v
abbrev Ï {V : Type*} (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] := G.degree v
abbrev Ð {V : Type*} (G : SimpleGraph V) (n : ℕ) := G.CliqueFree n
lemma Ñ {V : Type*} [Fintype V] (G : SimpleGraph V) (v w : V) [Fintype (G.neighborSet v)] : w ∈ Î G v ↔ G.Adj v w := G.mem_neighborFinset v w
lemma Ò {V : Type*} [Fintype V] (G : SimpleGraph V) {v : V} [Fintype (G.neighborSet v)] : (Î G v).card = Ï G v := G.card_neighborFinset_eq_degree v
lemma Ó {V : Type*} [Fintype V] (G : SimpleGraph V) {v : V} [DecidableRel G.Adj] [Fintype (G.neighborSet v)] : Î G v = univ.filter (G.Adj v) := by ext w; simp [G.mem_neighborFinset]
lemma Ô {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] [Fintype (Gᶜ.neighborSet v)] : Ï Gᶜ v = Fintype.card V - 1 - Ï G v := G.degree_compl v
lemma Õ {V : Type*} (G : SimpleGraph V) (h : G.CliqueFree 3) (v : V) : G.IsIndepSet (G.neighborSet v) := G.isIndepSet_neighborSet_of_triangleFree h v
abbrev Ö {V : Type*} (G : η V) [ε G.Adj] (S : θ V) (x : V) : ℕ := (S.filter (G.Adj x)).card
lemma Ø {α : Type*} [ζ α] {l a : δ α} {S : θ α} (b : a.Perm l) (h : l.toFinset = S) : a.toFinset = S := by rw [← h]; ext z; exact List.mem_toFinset.trans (b.mem_iff.trans List.mem_toFinset.symm)
def Ù {V : Type*} (G : η V) (A : θ V) (k : ℕ) : Prop :=
  ∀ S : θ V, S ⊆ A → Gᶜ.IsClique (S : Set V) → S.card < k
def Ú : δ κ → ℕ
  | [] => 0
  | b :: bs => 2 * Ú bs + b.toNat
def Û {V : Type*} (G : η V) [ε G.Adj] : δ V → γ
  | [] => []
  | v :: vs => Ú (vs.map fun w => decide (G.Adj v w)) :: Û G vs
def Ü : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, m => m % 2 + Ü n (m / 2)
def Ý : ℕ → γ → γ
  | _, [] => []
  | m, d :: ds => (d + m % 2) :: Ý (m / 2) ds
def Þ : γ → γ
  | [] => []
  | m :: t => Ü t.length m :: Ý m (Þ t)
def ß : γ → δ (ℕ × ℕ)
  | [] => [(0, 0)]
  | m :: t =>
    let a := ß t
    a.map (fun p => (2 * p.1, p.2)) ++
      (a.filter fun p => p.1 &&& m == 0).map (fun p => (2 * p.1 + 1, p.2 + 1))
def à (k : ℕ) (a : δ (ℕ × ℕ)) (b : γ) : κ :=
  a.all fun p => Nat.blt ((b.filter fun x => x &&& p.1 == 0).length + p.2) k
def á (k d : ℕ) (b : γ) : γ :=
  ((ß b).filter fun p => Nat.ble d (p.2 + 1) && Nat.blt (p.2 + 1) k).map Â
def â : γ → γ
  | [] => []
  | a :: t => (2 ^ t.length * a) :: â t
def ã (a b : γ) : γ := (2 ^ a.length - 1) :: â a ++ b
def ä (k : ℕ) (b : γ) (a : δ (ℕ × ℕ)) (c : γ) : κ :=
  à k a c && (Þ (â c ++ b)).all fun t => Nat.blt t k
def å (k d : ℕ) (b : γ) (f : δ (ℕ × ℕ)) (c : γ) : ℕ → δ (γ)
  | 0 => [[]]
  | j + 1 =>
    (å k d b f c j).flatMap fun g =>
      let e := g.getLast?.getD 0
      (c.filter fun a => Nat.ble e a && ä k b f (g ++ [a])).map fun a => g ++ [a]
def æ (k d : ℕ) (b : γ) : δ (γ) :=
  let c := ß b
  let a := á k d b
  ((å k d b c a d).map fun e => ã e b).filter fun r =>
    (Þ r).all fun t => Nat.ble d t && Nat.blt t k
def ç (a : γ → γ) : ℕ → ℕ → ℕ → δ (γ)
  | 0, _, _ => []
  | k + 1, n, cap => if n = 0 then [[]] else
    ((List.range (min cap (min k (n - 1)) + 1)).flatMap fun d =>
      (ç a k (n - 1 - d) (k - 1)).flatMap fun b =>
        (æ (k + 1) d b).map a).eraseDups
def è {V : Type*} (G : η V) [ε G.Adj] (b a : δ V) : γ :=
  a.map fun x => Ú (b.map fun y => decide (G.Adj x y))
def é {V : Type*} (G : η V) [ε G.Adj] (l : δ V) (v : V) : ℕ :=
  (l.filter fun w => decide (G.Adj v w)).length
def ê {V : Type*} [ζ V] (a : δ V) (S : θ V) : ℕ :=
  Ú (a.map fun x => decide (x ∈ S))
lemma ë {V : Type*} (G : η V) [ε G.Adj] (l : δ V) :
    (Û G l).length = l.length := by
  induction l with | nil => rfl | cons _ _ a => simp [Û, a]
lemma ì (b : κ) (n : ℕ) : (2 * n + b.toNat) / 2 = n := by cases b <;> (simp; try omega)
lemma í (b : κ) (n : ℕ) : (2 * n + b.toNat) % 2 = b.toNat := by cases b <;> simp
lemma î (b : κ) (n : ℕ) : Nat.bit b n = 2 * n + b.toNat := by cases b <;> simp [Nat.bit, Nat.two_mul]
lemma ï (l : δ κ) : Ü l.length (Ú l) = (l.filter id).length := by
  induction l with
  | nil => rfl
  | cons b l a => cases b <;> simp [Ü, Ú, a, show (2 * Ú l + 1) / 2 = Ú l by omega]; omega
lemma ð {V : Type*} (l : δ V) (p : V → κ) :
    Ü l.length (Ú (l.map p)) = (l.filter p).length := by
  have h := ï (l.map p); rw [List.length_map, List.filter_map] at h; simpa [Function.comp_def] using h
lemma ñ (l : δ κ) (a : γ) (h : l.length = a.length) :
    Ý (Ú l) a = List.zipWith (fun b d => d + b.toNat) l a := by
  induction l generalizing a with
  | nil => cases a <;> simp at h ⊢; rfl
  | cons b l c =>
    cases a with | nil => simp at h | cons x a =>
      simp only [À, Nat.succ.injEq] at h
      cases b <;> simp [Ý, Ú, c a h, show (2 * Ú l + 1) / 2 = Ú l by omega]
lemma ò {V : Type*} (G : η V) [ε G.Adj] (l : δ V) :
    Þ (Û G l) = l.map (é G l) := by
  induction l with
  | nil => rfl
  | cons v a g =>
    have h : Ý (Ú (a.map fun w => decide (G.Adj v w))) (Þ (Û G a)) =
        a.map (é G (v :: a)) := by
      rw [g, ñ _ _ (by simp)]
      clear g
      have c : ∀ u : δ V, List.zipWith (fun b d => d + b.toNat) (u.map fun w => decide (G.Adj v w)) (u.map (é G a)) = u.map (é G (v :: a)) := by
        intro u; induction u with
        | nil => rfl
        | cons w i e =>
          simp only [Á, List.zipWith_cons_cons, List.cons.injEq]
          refine ⟨?_, e⟩
          by_cases f : G.Adj v w <;> simp [é, f, G.adj_comm w v, Nat.add_comm]
      exact c a
    simp [Û, Þ, ë, ð, é, h]
lemma ó {V : Type*} [ζ V] (G : η V) [ε G.Adj]
    {l : δ V} (a : l.Nodup) (v : V) : é G l v = (l.toFinset.filter (G.Adj v)).card := by
  rw [é, ← Ω (a.filter _)]
  congr 1; ext x; simp
lemma ô {V : Type*} (b : δ V) (f g : V → κ) :
    Ú (b.map f) &&& Ú (b.map g) = 0 ↔ ∀ x ∈ b, f x = true → g x = false := by
  induction b with
  | nil => simp [Ú]
  | cons a l c =>
    simp only [Á, Ú, ← î, Nat.land_bit, List.forall_mem_cons]
    rw [î]; cases f a <;> cases g a <;> simp [c]
lemma õ {V : Type*} [ζ V] (l : δ V) (S : θ V) (p : V → κ) :
    ê l S &&& Ú (l.map p) = 0 ↔ ∀ x ∈ l, x ∈ S → p x = false := by
  simpa [ê] using ô l (fun x => decide (x ∈ S)) p
lemma ö {V : Type*} [ζ V] (a : δ V) (s t : θ V)
    (h : ∀ x ∈ a, x ∈ s ↔ x ∈ t) : ê a s = ê a t := by
  unfold ê; congr 1; exact Ì (fun x b => by simp only [h x b])
lemma ø {V : Type*} [ζ V] (G : η V) [ε G.Adj]
    (l : δ V) (v : V) :
    Ú (l.map fun w => decide (G.Adj v w)) = ê l (l.toFinset.filter (G.Adj v)) := by
  unfold ê; congr 1; exact Ì fun x a => by simp [a]
lemma ù {V : Type*} [ζ V] (G : η V) [ε G.Adj]
    (l : δ V) (u : l.Nodup) (S : θ V) (b : S ⊆ l.toFinset)
    (c : Gᶜ.IsClique (S : Set V)) : (ê l S, S.card) ∈ ß (Û G l) := by
  induction l generalizing S with
  | nil =>
    have : S = ∅ := subset_empty.mp (by simpa using b)
    subst this; simp [ê, Ú, ß, Û]
  | cons v a t =>
    have d := Ξ u
    by_cases o : v ∈ S
    · let T := S.erase v
      have i : T ⊆ a.toFinset := by
        intro x g; have n := ρ g
        have := b n.2; simp [n.1] at this; exact ω this
      have k : Gᶜ.IsClique (T : Set V) := c.subset (coe_subset.mpr (erase_subset ..))
      have q := t d.2 T i k
      have s : ê a S = ê a T := ö a S T (fun x g => by simp [T, show x ≠ v from fun e => d.1 (e ▸ g)])
      have p : ê a T &&& Ú (a.map fun w => decide (G.Adj v w)) = 0 := by
        rw [õ]; intro x _ r
        have m := ρ r
        exact decide_eq_false (c o m.2 m.1.symm).2
      have f : S.card = T.card + 1 := by have := card_erase_add_one o; change T.card + 1 = S.card at this; omega
      simp only [Û, ß, List.mem_append, List.mem_map, List.mem_filter]
      exact Or.inr ⟨(ê a T, T.card), ⟨q, by simp [p]⟩, by simp [ê, Ú, o, f] at s ⊢; exact s.symm⟩
    · have j : S ⊆ a.toFinset := by
        intro x g; have := b g; simp at this
        rcases this with rfl | h; exact (o g).elim; exact ω h
      simp only [Û, ß, List.mem_append, List.mem_map]
      exact Or.inl ⟨(ê a S, S.card), t d.2 S j c, by simp [ê, Ú, o]⟩
lemma ú (b : γ) : ∀ p ∈ ß b, Ü b.length p.1 = p.2 := by
  induction b with
  | nil => intro p a; simp [ß] at a; subst a; rfl
  | cons m t c =>
    intro p a; simp only [ß, List.mem_append, List.mem_map, List.mem_filter] at a
    rcases a with ⟨q, hq, rfl⟩ | ⟨q, ⟨hq, _⟩, rfl⟩
    · simp [Ü, c q hq]
    · simp only [À, Ü, show (2 * q.1 + 1) % 2 = 1 by omega, show (2 * q.1 + 1) / 2 = q.1 by omega, c q hq]; omega
lemma û {V : Type*} [ζ V] (G : η V) [ε G.Adj]
    (d : (Ð G) 3) (A : θ V) (v : V) : Gᶜ.IsClique ((A.filter (G.Adj v) : θ V) : Set V) := by
  rw [G.isClique_compl]; intro x c y b a
  exact (Õ G) d v
    (μ (mem_coe.mp c)).2 (μ (mem_coe.mp b)).2 a
lemma ü {V : Type*} [ζ V] (G : η V) [ε G.Adj]
    (A : θ V) (k : ℕ) (U : Ù G A k) (b a : δ V)
    (P : (b ++ a).Nodup) (r : (b ++ a).toFinset ⊆ A)
    (W : Gᶜ.IsClique (b.toFinset : Set V)) :
    à k (ß (Û G a)) (è G a b) = true := by
  have N : a.Nodup := (List.nodup_append.mp P).2.1
  have o : b.Nodup := (List.nodup_append.mp P).1
  have d : ∀ x ∈ b, ∀ y ∈ a, x ≠ y := (List.nodup_append.mp P).2.2
  have m : ∀ p ∈ ß (Û G a),
      ∃ S : θ V, S ⊆ a.toFinset ∧ Gᶜ.IsClique (S : Set V) ∧ p = (ê a S, S.card) := by
    clear P r W U o d
    induction a with
    | nil => intro p z; simp [Û, ß] at z; subst z; exact ⟨∅, by simp, by simp, rfl⟩
    | cons v Q T =>
      have g := Ξ N
      intro p z
      simp only [Û, ß, List.mem_append, List.mem_map, List.mem_filter] at z
      rcases z with ⟨q, hq, rfl⟩ | ⟨q, ⟨hq, hd⟩, rfl⟩
      · obtain ⟨S, j, K, rfl⟩ := T g.2 q hq
        have l : v ∉ S := fun h => g.1 (Γ (j h))
        exact ⟨S, j.trans (by simp), K, by simp [ê, Ú, l]⟩
      · obtain ⟨S, j, K, rfl⟩ := T g.2 q hq
        have l : v ∉ S := fun h => g.1 (Γ (j h))
        have L : ∀ x ∈ Q, x ∈ S → ¬ G.Adj v x := fun x c s =>
          of_decide_eq_false ((õ Q S _).mp (Ç hd) x c s)
        refine ⟨insert v S, insert_subset (by simp) (j.trans (by simp)), ?_, ?_⟩
        · rw [coe_insert, isClique_insert_of_notMem l]
          exact ⟨K, fun x c => ⟨fun e => l (e ▸ c), L x (Γ (j c)) c⟩⟩
        · have Y := ö Q (insert v S) S (fun x c => by simp [show x ≠ v from fun e => g.1 (e ▸ c)])
          simp [ê, Ú, l, Ã l] at Y ⊢; omega
  rw [à, List.all_eq_true]
  intro p z
  obtain ⟨S, j, K, rfl⟩ := m p z
  let F := b.filter fun x => Ú (a.map fun y => decide (G.Adj x y)) &&& ê a S == 0
  have C : ((è G a b).filter fun x => x &&& ê a S == 0).length = F.length := by
    simp [è, F, List.filter_map, Function.comp_def]
  rw [C, Nat.blt_eq]
  have O : F.Nodup := o.filter _
  have i : Disjoint F.toFinset S := by
    rw [Finset.disjoint_left]; intro x R s
    exact d x (Θ (Γ R)).1 x (Γ (j s)) rfl
  have M : Gᶜ.IsClique ((F.toFinset ∪ S : θ V) : Set V) := by
    intro x c y n D
    simp only [coe_union, Set.mem_union, mem_coe] at c n
    have f : ∀ u ∈ F.toFinset, ∀ v ∈ S, Gᶜ.Adj u v := by
      intro u X v l
      have I := Θ (Γ X)
      have B := (õ a S (fun w => decide (G.Adj u w))).mp (by rw [Nat.and_comm]; exact Ç I.2)
      have E := Γ (j l)
      exact ⟨d u I.1 v E, of_decide_eq_false (B v E l)⟩
    rcases c with c | c <;> rcases n with n | n
    · exact W (ω (Θ (Γ c)).1)
        (ω (Θ (Γ n)).1) D
    · exact f x c y n
    · exact (f y n x c).symm
    · exact K c n D
  have t : F.toFinset ∪ S ⊆ A := by
    refine union_subset (fun x c => r (by simp [(Θ (Γ c)).1]))
      (fun x c => r (by simp [Γ (j c)]))
  have J := U (F.toFinset ∪ S) t M
  rw [card_union_of_disjoint i, Ω O] at J
  exact J
lemma ý (a b : δ κ) : Ú (a ++ b) = Ú a + 2 ^ a.length * Ú b := by
  induction a with
  | nil => simp [Ú]
  | cons x d c => simp [Ú, c, pow_succ]; ring
lemma þ (n : ℕ) : Ú (Ψ n false) = 0 := by
  induction n with | zero => rfl | succ n a => simp [List.replicate_succ, Ú, a]
lemma ÿ (n : ℕ) : Ú (Ψ n true) = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n a =>
    have b : 0 < 2 ^ n := Nat.two_pow_pos n
    simp [List.replicate_succ, Ú, a, pow_succ]; omega
lemma Ā {V : Type*} (G : η V) [ε G.Adj] (c d : δ V)
    (h : ∀ x ∈ c, ∀ y ∈ c, ¬ G.Adj x y) :
    Û G (c ++ d) = â (è G d c) ++ Û G d := by
  induction c with
  | nil => rfl
  | cons x g i =>
    have e : g.map (fun w => decide (G.Adj x w)) = Ψ g.length false := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by simp, fun b f => ?_⟩
      obtain ⟨y, j, rfl⟩ := Δ f
      exact decide_eq_false (h x (.head _) y (.tail _ j))
    simp only [List.cons_append, Û, List.map_append, ý, e, List.length_replicate,
      þ, Nat.zero_add, è, Á, â, List.length_map,
      i (fun a k b f => h a (.tail _ k) b (.tail _ f))]
lemma ā {V : Type*} (G : η V) [ε G.Adj]
    (r : V) (a c : δ V) (j : ∀ x ∈ a, G.Adj r x) (m : ∀ x ∈ c, ¬ G.Adj r x)
    (l : (Ð G) 3) :
    Û G (r :: a ++ c) = ã (è G c a) (Û G c) := by
  have h : a.map (fun w => decide (G.Adj r w)) = Ψ a.length true := by
    apply List.eq_replicate_iff.mpr; refine ⟨by simp, fun b d => ?_⟩
    obtain ⟨x, f, rfl⟩ := Δ d; exact decide_eq_true (j x f)
  have g : c.map (fun w => decide (G.Adj r w)) = Ψ c.length false := by
    apply List.eq_replicate_iff.mpr; refine ⟨by simp, fun b d => ?_⟩
    obtain ⟨x, f, rfl⟩ := Δ d; exact decide_eq_false (m x f)
  have i : ∀ x ∈ a, ∀ y ∈ a, ¬ G.Adj x y := fun x f y k e =>
    (Õ G) l r (j x f) (j y k) e.ne e
  simp only [List.cons_append, Û, List.map_append, ý, h, g,
    List.length_replicate, ÿ, þ, Nat.mul_zero, Nat.add_zero,
    Ā G a c i, ã, è, List.length_map]
lemma Ă {V : Type*} [ζ V] (G : η V) [ε G.Adj]
    (N : θ V) (c : δ V) :
    ∃ front : δ V, front.Nodup ∧ front.toFinset = N ∧ (è G c front).Pairwise (· ≤ ·) := by
  let f : V → ℕ := fun x => Ú (c.map fun y => decide (G.Adj x y))
  let l := N.toList.mergeSort (fun a b => decide (f a ≤ f b))
  have e : l.Perm N.toList := List.mergeSort_perm _ _
  refine ⟨l, e.nodup_iff.mpr (nodup_toList N), by ext x; simp [e.mem_iff], ?_⟩
  rw [è, List.pairwise_map]
  have d := List.pairwise_mergeSort (le := fun a b => decide (f a ≤ f b))
    (fun _ _ _ i g => decide_eq_true (Nat.le_trans (Æ i) (Æ g)))
    (fun a b => by simp [Nat.le_total]) N.toList
  exact d.imp (fun h => Æ h)
lemma ă {V : Type*} [ζ V] (G : η V) [ε G.Adj]
    (c : (Ð G) 3) (A : θ V) (k : ℕ) (e : Ù G A k) (l : δ V)
    (b : l.Nodup) (a : l.toFinset ⊆ A) :
    (Þ (Û G l)).all (fun t => Nat.blt t k) = true := by
  rw [ò, List.all_eq_true]
  intro d f; obtain ⟨v, _, rfl⟩ := Δ f
  rw [ó G b, Nat.blt_eq]
  exact e _ ((Í ..).trans a) (û G c _ v)
lemma Ą (k d : ℕ) (b : γ) (j : δ (ℕ × ℕ)) (f : γ)
    (e : γ) (i : ∀ x ∈ e, x ∈ f) (g : e.Pairwise (· ≤ ·))
    (c : ∀ u w, e = u ++ w → ä k b j u = true) :
    e ∈ å k d b j f e.length := by
  induction e using List.reverseRecOn with
  | nil => simp [å]
  | append_singleton e a m =>
    have l : e ∈ å k d b j f e.length :=
      m (fun x n => i x (by simp [n])) (g.sublist (List.sublist_append_left ..))
        (fun u w h => c u (w ++ [a]) (by simp [h]))
    simp only [List.length_append, List.length_singleton, å, List.mem_flatMap, List.mem_map, List.mem_filter]
    refine ⟨e, l, a, ⟨i a (by simp), ?_⟩, rfl⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨Nat.ble_eq.mpr ?_, c (e ++ [a]) [] (by simp)⟩
    cases hlast : e.getLast? with
    | none => simp
    | some p =>
      simp only [Option.getD_some]
      exact (List.pairwise_append.mp g).2.2 p (List.mem_of_getLast? hlast) a (by simp)
lemma ą {V : Type*} [ζ V] (G : η V) [ε G.Adj]
    (J : (Ð G) 3) (A : θ V) (k : ℕ) (M : Ù G A (k + 1)) (r : V) (n : r ∈ A) :
    let N := A.filter (G.Adj r); let B := A \ insert r N
    B.card + N.card + 1 = A.card ∧ Ù G B k ∧ (∀ x ∈ B, ¬ G.Adj r x) ∧
    (∀ u ∈ N, A.filter (G.Adj u) = insert r (B.filter (G.Adj u)) ∧ Ö G B u + 1 = Ö G A u) ∧
    (∀ a b : δ V, a.Nodup → b.Nodup → a.toFinset = N → b.toFinset = B →
      (r :: a ++ b).Nodup ∧ (r :: a ++ b).toFinset = A ∧
      (∀ x ∈ a, G.Adj r x) ∧ (∀ x ∈ b, ¬ G.Adj r x) ∧ Gᶜ.IsClique (a.toFinset : Set V)) := by
  intro N B
  have l : r ∉ N := by simp [N]
  have q : r ∉ B := by simp [B]
  have c : ∀ x ∈ B, ¬ G.Adj r x := fun x d g =>
    (ξ d).2 (mem_insert_of_mem (ν ⟨(ξ d).1, g⟩))
  refine ⟨?_, ?_, c, ?_, ?_⟩
  · have o := Ä (insert_subset n (Í (G.Adj r) A))
    rw [Ã l] at o; change B.card + (N.card + 1) = A.card at o; omega
  · intro S F O; have p : r ∉ S := fun h => q (F h)
    have o := M (insert r S) (insert_subset n (F.trans sdiff_subset))
      (by rw [coe_insert, isClique_insert_of_notMem p]; exact ⟨O, fun x d => ⟨fun e => p (e ▸ d), c x (F d)⟩⟩)
    rw [Ã p] at o; omega
  · intro u L; have j := (μ L).2
    have m : A.filter (G.Adj u) = insert r (B.filter (G.Adj u)) := by
      ext y; simp only [mem_filter, mem_insert, mem_sdiff, B, N]
      refine ⟨fun ⟨yA, uy⟩ => ?_, fun h => h.elim (fun e => e ▸ ⟨n, j.symm⟩) fun ⟨⟨yA, _⟩, uy⟩ => ⟨yA, uy⟩⟩
      by_cases I : y = r; exact Or.inl I
      exact Or.inr ⟨⟨yA, not_or.mpr ⟨I, fun K => J _ (is3Clique_triple_iff.mpr ⟨j, K.2, uy⟩)⟩⟩, uy⟩
    exact ⟨m, by simp only [Ö]; rw [m, Ã (fun h => q (μ h).1)]⟩
  · intro a b z D C E
    have g : ∀ x ∈ a, G.Adj r x := fun x d => (μ (C ▸ ω d)).2
    have f : ∀ x ∈ b, ¬ G.Adj r x := fun x d => c x (E ▸ ω d)
    refine ⟨List.nodup_cons.mpr ⟨by
        change r ∉ a ++ b; rw [List.mem_append, not_or]
        exact ⟨fun h => l (C ▸ ω h), fun h => q (E ▸ ω h)⟩,
      List.nodup_append.mpr ⟨z, D, fun x d y s e => f y s (e ▸ g x d)⟩⟩, ?_, g, f, ?_⟩
    · ext x; simp only [List.toFinset_cons, List.toFinset_append, C, E, B, N, mem_insert, mem_union, mem_sdiff, mem_filter]
      by_cases i : x = r; subst i; simp [n]
      by_cases v : x ∈ A <;> by_cases w : G.Adj r x <;> simp [i, v, w]
    · rw [G.isClique_compl]; intro x d y s t
      exact (Õ G) J r (g x (Γ d)) (g y (Γ s)) t
lemma Ć (k d : ℕ) (b : γ) (x : ℕ) (e : x ∈ á k d b) : d ≤ Ü b.length x + 1 := by
  obtain ⟨p, f, rfl⟩ := Δ e
  obtain ⟨a, c⟩ := Θ f
  have g := È (σ c).1
  rw [ú b p a]; exact g
lemma ć {V : Type*} [ζ V] (G : η V) [ε G.Adj]
    (j : (Ð G) 3) (q : γ → γ)
    (E : ∀ l : δ V, ∃ l' : δ V, l'.Perm l ∧ Û G l' = q (Û G l))
    (k : ℕ) (A : θ V) (o : ℕ) (D : Ù G A k)
    (ὗ : A.Nonempty → ∃ x ∈ A, Ö G A x ≤ o) :
    ∃ l : δ V, l.Nodup ∧ l.toFinset = A ∧ Û G l ∈ ç q k A.card o := by
  induction k generalizing A o with
  | zero => have := D ∅ (empty_subset _) (by simp); simp at this
  | succ k ὕ =>
    by_cases ὔ : A.card = 0
    · have := card_eq_zero.mp ὔ; subst this; exact ⟨[], List.nodup_nil, rfl, by simp [ç, Û]⟩
    · have J : A.Nonempty := card_pos.mp (by omega)
      obtain ⟨r, Ὑ, i⟩ := A.exists_min_image (Ö G A) J
      let N := A.filter (G.Adj r); let B := A \ insert r N; let d := N.card
      obtain ⟨R, K, _, O, Z⟩ := ą G j A k D r Ὑ
      have hu' : d ≤ o := by obtain ⟨x, f, Ὓ⟩ := ὗ J; exact (i x f).trans Ὓ
      have Ὕ : d ≤ k := Nat.le_of_lt_succ (D N (Í ..) (û G j A r))
      obtain ⟨a, P, ὒ, Ὅ⟩ := ὕ B (k - 1) K
        (by rintro ⟨x, f⟩; have := K (B.filter (G.Adj x)) (Í ..) (û G j B x); exact ⟨x, f, by dsimp only [Ö]; omega⟩)
      obtain ⟨b, M, Ὃ, C⟩ := Ă G N a
      obtain ⟨e, c, ὓ, L, _⟩ := Z b a M P Ὃ ὒ
      have ὡ : b.length = d := by rw [← Ω M, Ὃ]
      let I := è G a b
      have Q : Û G (r :: b ++ a) = ã I (Û G a) := ā G r b a ὓ L j
      have Ὗ : ∀ s ∈ I, s ∈ á (k + 1) d (Û G a) := fun s X => by
        obtain ⟨x, f, rfl⟩ := Δ X
        have ὐ : x ∈ N := Ὃ ▸ ω f
        have ὣ := i x (Í _ _ ὐ); have ὢ := D (A.filter (G.Adj x)) (Í ..) (û G j A x)
        have ὤ := (O x ὐ).2
        have S := ù G a P (a.toFinset.filter (G.Adj x)) (Í ..) (û G j _ x)
        change Ú (a.map fun y => decide (G.Adj x y)) ∈ _; rw [ø]
        exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨S, by simp [ὒ]; dsimp only [d, N, B, Ö] at *; omega⟩, rfl⟩
      have n : ∀ u w, I = u ++ w → ä (k + 1) (Û G a) (ß (Û G a)) u = true := fun u w h => by
        let z := b.take u.length
        have hu' : è G a z = u := by change (b.take u.length).map _ = u; rw [List.map_take, show b.map _ = u ++ w from h, List.take_left]
        have p := (List.take_sublist u.length b).append (List.Sublist.refl a)
        have snd : (z ++ a).Nodup := (Ξ e).2.sublist p
        have ὑ : (z ++ a).toFinset ⊆ A := fun x f => c ▸ ω (.tail _ (p.subset (Γ f)))
        have ha' : ∀ x ∈ z, G.Adj r x := fun x f => ὓ x ((List.take_sublist u.length b).subset f)
        have Y : Gᶜ.IsClique (z.toFinset : Set V) := by
          rw [G.isClique_compl]; intro x f y T m
          exact (Õ G) j r (ha' x (Γ f)) (ha' y (Γ T)) m
        have ὠ := Ā G z a (fun x f y T m => (Õ G) j r (ha' x f) (ha' y T) m.ne m)
        rw [ä, ← hu', Bool.and_eq_true_iff]
        exact ⟨ü G A (k + 1) D z a snd ὑ Y, by rw [← ὠ]; exact ă G j A (k + 1) D _ snd ὑ⟩
      have F : ã I (Û G a) ∈ æ (k + 1) d (Û G a) := by
        rw [æ, List.mem_filter]
        refine ⟨List.mem_map.mpr ⟨I, by simpa [I, è, ὡ] using Ą (k + 1) d (Û G a) (ß (Û G a)) (á (k + 1) d (Û G a)) I Ὗ C n, rfl⟩, ?_⟩
        rw [← Q, ò, List.all_eq_true]; intro t W
        obtain ⟨v, ὖ, rfl⟩ := Δ W; rw [ó G e, c]
        have U : v ∈ A := c ▸ ω ὖ
        have := i v U; have := D (A.filter (G.Adj v)) (Í ..) (û G j A v)
        simp; dsimp only [d, N, Ö] at *; omega
      obtain ⟨l, g, Ὄ⟩ := E (r :: b ++ a)
      refine ⟨l, g.nodup_iff.mpr e, Ø g c, ?_⟩
      rw [Ὄ, Q, ç, if_neg ὔ]; apply List.mem_eraseDups.mpr; apply List.mem_flatMap.mpr
      have hBc' : A.card - 1 - d = B.card := by dsimp only [d, N, B] at *; omega
      exact ⟨d, List.mem_range.mpr (by dsimp only [d, N, B] at *; omega), List.mem_flatMap.mpr ⟨Û G a, by simpa only [hBc'] using Ὅ, List.mem_map.mpr ⟨_, F, rfl⟩⟩⟩
def Ĉ {α : Type*} : ℕ → δ α → δ α
  | 0, x :: y :: xs => y :: x :: xs
  | i + 1, x :: xs => x :: Ĉ i xs
  | _, l => l
lemma ĉ {α : Type*} (i : ℕ) (l : δ α) : (Ĉ i l).Perm l := by
  induction i generalizing l with
  | zero => cases l with | nil => rfl | cons a l => cases l with | nil => rfl | cons b l => exact List.Perm.swap a b l
  | succ i c => cases l with | nil => rfl | cons a l => exact List.Perm.cons a (c l)
def Ċ : ℕ → ℕ → ℕ
  | 0, x => 4 * (x / 4) + 2 * (x % 2) + (x / 2) % 2
  | i + 1, x => 2 * Ċ i (x / 2) + x % 2
lemma ċ (i x : ℕ) : Ċ i (Ċ i x) = x := by
  induction i generalizing x with
  | zero =>
    simp only [Ċ]
    have c : (4 * (x / 4) + 2 * (x % 2) + x / 2 % 2) / 4 = x / 4 := by omega
    have b : (4 * (x / 4) + 2 * (x % 2) + x / 2 % 2) % 2 = x / 2 % 2 := by omega
    have d : (4 * (x / 4) + 2 * (x % 2) + x / 2 % 2) / 2 % 2 = x % 2 := by omega
    rw [c, b, d]; omega
  | succ i a =>
    simp only [Ċ]
    have f : (2 * Ċ i (x / 2) + x % 2) / 2 = Ċ i (x / 2) := by omega
    have e : (2 * Ċ i (x / 2) + x % 2) % 2 = x % 2 := by omega
    rw [f, e, a]; omega
lemma Č (i : ℕ) (l : δ κ) (h : i + 2 ≤ l.length) :
    Ú (Ĉ i l) = Ċ i (Ú l) := by
  induction i generalizing l with
  | zero =>
    obtain ⟨a, b, t, rfl⟩ : ∃ a b t, l = a :: b :: t := by
      cases l with | nil => simp at h | cons a l => cases l with | nil => simp at h | cons b t => exact ⟨_, _, _, rfl⟩
    cases a <;> cases b <;> simp [Ĉ, Ú, Ċ] <;> omega
  | succ i c =>
    cases l with
    | nil => simp at h
    | cons a t =>
      have e := c t (by simp at h; omega)
      cases a <;> simp [Ĉ, Ú, Ċ, e, show (2 * Ú t + 1) / 2 = Ú t by omega]
lemma č {α β : Type*} (f : α → β) (i : ℕ) (l : δ α) :
    (Ĉ i l).map f = Ĉ i (l.map f) := by
  induction i generalizing l with
  | zero => cases l with | nil => rfl | cons a l => cases l <;> rfl
  | succ i b => cases l with | nil => rfl | cons a l => simp [Ĉ, b]
def Ď : ℕ → γ → γ
  | 0, p :: q :: rs => (p % 2 + 2 * q) :: (p / 2) :: rs
  | i + 1, p :: rs => Ċ i p :: Ď i rs
  | _, l => l
lemma ď {V : Type*} (G : η V) [ε G.Adj]
    (i : ℕ) (l : δ V) (h : i + 2 ≤ l.length) : Û G (Ĉ i l) = Ď i (Û G l) := by
  induction i generalizing l with
  | zero =>
    obtain ⟨a, b, t, rfl⟩ : ∃ a b t, l = a :: b :: t := by
      cases l with | nil => simp at h | cons a l => cases l with | nil => simp at h | cons b t => exact ⟨_, _, _, rfl⟩
    by_cases c : G.Adj a b <;> simp [Ĉ, Ď, Û, Ú, c, G.adj_comm b a]
    omega
  | succ i e =>
    cases l with
    | nil => simp at h
    | cons a t =>
      have d : i + 2 ≤ t.length := by simp at h; omega
      simp only [Ĉ, Û, č, Ď, List.cons.injEq]
      exact ⟨Č i _ (by simpa using d), e t d⟩
def Đ (a b : γ) : γ :=
  a.foldl (fun l i => if i + 2 ≤ l.length then Ď i l else l) b
def đ (n : ℕ) (a : γ) (m : ℕ) : ℕ :=
  a.foldl (fun x i => if i + 2 ≤ n then Ċ i x else x) m
lemma Ē (n : ℕ) (a : γ) (m : ℕ) :
    đ n a.reverse (đ n a m) = m := by
  induction a generalizing m with
  | nil => rfl
  | cons i b c =>
    simp only [List.reverse_cons, đ, List.foldl_cons, List.foldl_append, List.foldl_nil]
    change (if i + 2 ≤ n then Ċ i (đ n b.reverse (đ n b _))
      else đ n b.reverse (đ n b _)) = m
    rw [c]
    split_ifs <;> simp [ċ]
lemma ē {V : Type*} (G : η V) [ε G.Adj]
    (c : γ) (a b : δ V) :
    ∃ base' : δ V, base'.Perm a ∧
      Û G base' = Đ c (Û G a) ∧
      è G base' b = (è G a b).map (đ a.length c) := by
  induction c generalizing a with
  | nil => exact ⟨a, .refl _, rfl, by change _ = (è G a b).map id; simp⟩
  | cons i m l =>
    by_cases e : i + 2 ≤ a.length
    · obtain ⟨k, g, h, j⟩ := l (Ĉ i a)
      have f : (Ĉ i a).length = a.length := (ĉ i a).length_eq
      refine ⟨k, g.trans (ĉ ..), ?_, ?_⟩
      · simpa [Đ, ë, e, ď G i a e] using h
      · rw [j, f]
        have d : è G (Ĉ i a) b = (è G a b).map (Ċ i) := by
          simp only [è, List.map_map]
          apply Ì; intro u _
          simp only [Function.comp_def, č]; exact Č i _ (by simpa using e)
        rw [d, List.map_map]
        apply Ì; intro x _; simp [đ, e]
    · obtain ⟨k, g, h, j⟩ := l a
      refine ⟨k, g, by simpa [Đ, ë, e] using h, ?_⟩
      rw [j]; apply Ì; intro x _; simp [đ, e]
lemma Ĕ {V : Type*} (G : η V) [ε G.Adj]
    (a : γ) (l : δ V) : ∃ b, b.Perm l ∧ Û G b = Đ a (Û G l) := by
  obtain ⟨b, c, d, _⟩ := ē G a l []; exact ⟨b, c, d⟩
lemma ĕ (g : γ) : (Þ g).length = g.length := by
  have a (b : γ) (m : ℕ) : (Ý m b).length = b.length := by
    induction b generalizing m with | nil => rfl | cons _ _ c => simp [Ý, c]
  induction g with | nil => rfl | cons _ _ c => simp [Þ, a, c]
lemma Ė (a : γ) (m : ℕ) : (Ý m a).sum = a.sum + Ü a.length m := by
  induction a generalizing m with | nil => rfl | cons _ _ b => simp [Ý, Ü, b]; omega
def ė : γ → ℕ
  | [] => 0
  | m :: t => Ü t.length m + ė t
lemma Ę (a : γ) : (Þ a).sum = 2 * ė a := by
  induction a with | nil => rfl | cons m t b => simp [Þ, ė, Ė, ĕ, b]; omega
lemma ę (n a j : ℕ) : Ü (j + n) (2 ^ j * a) = Ü n a := by
  induction j with
  | zero => simp
  | succ j b =>
    have e : 2 ^ (j + 1) * a = 2 * (2 ^ j * a) := by rw [pow_succ]; ring
    rw [Nat.succ_add, Ü, e]; simp [b]
lemma Ě (d n : ℕ) : Ü (d + n) (2 ^ d - 1) = d := by
  induction d with
  | zero =>
    have h (t : ℕ) : Ü t 0 = 0 := by induction t with | zero => rfl | succ _ a => simp [Ü, a]
    simp [h]
  | succ d a =>
    have b : 0 < 2 ^ d := Nat.two_pow_pos _
    have split : 2 ^ (d + 1) - 1 = 2 * (2 ^ d - 1) + 1 := by rw [pow_succ]; omega
    rw [Nat.succ_add, Ü, split, show (2 * (2 ^ d - 1) + 1) / 2 = 2 ^ d - 1 by omega, a]; omega
lemma ě (a : γ) : (â a).length = a.length := by
  induction a with | nil => rfl | cons _ _ b => simp [â, b]
lemma Ĝ (d b : γ) :
    ė (ã d b) = d.length + (d.map (Ü b.length)).sum + ė b := by
  have h (c : γ) : ė (â c ++ b) = (c.map (Ü b.length)).sum + ė b := by
    induction c with
    | nil => simp [â]
    | cons a c e => simp [â, ė, ě, ę, e, Nat.add_assoc]
  simp [ã, ė, ě, Ě, h, Nat.add_assoc]
def ĝ : ℕ → ℕ → γ
  | 0, _ => []
  | k + 1, v => (v % 16) :: ĝ k (v / 16)
def Ğ : γ := [3, 2, 6, 3, 2, 2, 1, 0]
def ğ : γ := [3, 12, 9, 3, 2, 2, 1, 0]
def Ġ : γ := [3, 2, 2, 1, 0]
def ġ (a b c : ℕ) (v : γ) : γ × γ := (7::a::b::c::Ğ, v)
def Ģ (a b c : ℕ) (v : γ) : γ × γ := (7::a::b::c::ğ, v)
def ģ (a b : ℕ) (v : γ) : γ × γ := (3::a::b::Ğ, v)
def Ĥ (a b : ℕ) (v : γ) : γ × γ := (3::a::b::ğ, v)
def ĥ (a : ℕ) (v : γ) : γ × γ := (1::a::Ġ, v)
def Ħ (a b : ℕ) (v : γ) : γ × γ := (3::a::b::Ġ, v)
def ħ (a b : ℕ) (v : γ) : γ × γ := ([3,a,b,3,2,1,0], v)
def Ĩ (a b : ℕ) (v : γ) : γ × γ := ([3,a,b,1,1,1,0], v)
def ĩ : γ := ĝ 2 0x64
def Ī : γ := ĝ 26 0x45678934567845673456345343
def ī : γ := ĝ 3 0x975
def Ĭ : γ := ĝ 2 0x35
def ĭ : γ := ĝ 24 0x456789345678456734564534
def Į : γ := ĝ 3 0x179
def į : γ := ĝ 8 0x45342345
def İ : γ := ĝ 26 0x9a89789a678956789a45678912
def ı : γ := ĝ 32 0xa8645345678923456789a10123456789
def Ĳ : γ := ĝ 28 0xa9a89a789a678956789a45678912
def ĳ : γ := ĝ 34 0xa896745345678923456789a10123456789
def Ĵ : γ := ĝ 27 0x9a89789a678956789a456789212
def ĵ : γ := ĝ 36 0xa86453456789a23456789a1230123456789a
def Ķ : γ := ĝ 38 0xa8967453456789a23456789a1230123456789a
def ķ : γ := ĝ 26 0x9a89789a6789a56789a456789a
def ĸ : γ := ĝ 28 0xa9a89a789a6789a56789a456789a
def Ĺ : γ := ĝ 27 0x9a89789a6789a56789a456789a2
def ĺ : γ := ĝ 27 0xa989a789a6789a56789456789a1
def Ļ : γ := ĝ 28 0x3456789345678345673456345343
def ļ : γ := ĝ 26 0x34567893456783456734564534
def Ľ : δ (γ × γ) := [([1,2,1,0],ĝ 1 0x2),ĥ 2 (ĝ 2 0x42),ĥ 4 (ĝ 4 0x4523),ĥ 8 (ĝ 6 0x453234),ĥ 9 (ĝ 2 0x42),ĥ 12 į,ĥ 16 į,ĥ 17 (ĝ 4 0x4523),ĥ 18 (ĝ 6 0x453234),ħ 2 2 (ĝ 19 0x4345234512345012345),ħ 2 4 (ĝ 18 0x434523451234012345),ħ 2 6 (ĝ 16 0x3423451234012345),Ĩ 2 10 (ĝ 16 0x3423451234501234),ħ 4 8 (ĝ 16 0x4345234512301234),Ĩ 4 9 (ĝ 8 0x52312012),ħ 4 9 (ĝ 14 0x34234512301234),Ħ 4 9 (ĝ 2 0x53),ħ 8 8 (ĝ 15 0x434523451230123),Ĩ 8 9 (ĝ 12 0x234512012345),ħ 8 9 (ĝ 13 0x3423451230123),Ħ 8 17 (ĝ 4 0x5634),Ĩ 10 8 (ĝ 11 0x32341230123),Ĩ 10 10 (ĝ 12 0x545342123012),ħ 12 8 (ĝ 10 0x3234123012),([3,12,9,1,0,1,0],ĝ 2 0x51),Ħ 12 17 ĩ,Ĩ 16 9 (ĝ 5 0x23450),Ħ 16 18 (ĝ 6 0x564345),Ĩ 18 10 (ĝ 7 0x5453451),Ħ 18 18 (ĝ 4 0x6453),Ħ 24 16 (ĝ 9 0x564534561),Ħ 24 17 (ĝ 8 0x56453456),Ħ 24 18 (ĝ 10 0x6564563456),Ģ 24 66 137 (ĝ 13 0x9a78453452340),Ģ 24 130 145 (ĝ 16 0x9a87894534523450),Ģ 24 146 145 ī,ġ 24 194 129 (ĝ 3 0xa82),Ģ 24 194 129 (ĝ 19 0x9a89789a54534523450),ġ 24 194 137 (ĝ 3 0xa82),Ģ 24 194 137 (ĝ 48 0xa89786756789a45678934567234567812345678901234567),Ģ 24 194 145 (ĝ 47 0xa89786756789a4567893456782345678123456780123456),ġ 36 132 146 ĩ,ġ 36 140 146 ĩ,ġ 36 196 130 (ĝ 5 0xa8642),ġ 36 196 134 (ĝ 5 0xa8642),ġ 36 196 146 ĩ,ġ 260 140 144 İ,ġ 260 140 145 (ĝ 34 0x9a89789a67856784563452312345601234),ġ 260 140 146 (ĝ 19 0x9a86789434523410123),ġ 260 268 145 ı,Ģ 260 268 145 ī,ġ 264 146 144 Ĳ,ġ 264 146 145 (ĝ 21 0x9a8678943456234101234),ġ 264 146 146 (ĝ 32 0x9a89789a678567845634523123450123),ġ 264 274 146 ĳ,ġ 280 146 144 Ĵ,ġ 280 146 146 (ĝ 3 0x641),ġ 280 194 129 ĵ,ġ 280 194 144 Ĵ,ġ 280 194 145 ĵ,ġ 280 194 146 Ĳ,ġ 280 274 146 (ĝ 6 0xa86421),ġ 292 196 130 Ķ,ġ 292 196 134 ĩ,ġ 292 196 144 (ĝ 29 0xa9a89a789a678956789a456789212),ġ 292 196 145 İ,ġ 292 196 146 Ķ,ġ 292 268 145 (ĝ 4 0xa821),Ģ 292 268 145 ī,ġ 384 258 134 ķ,Ģ 384 258 134 (ĝ 23 0x8456789a345678923456780),ġ 384 260 137 ĸ,Ģ 384 260 145 (ĝ 27 0xa89a7456789a345678923456780),Ģ 384 264 137 (ĝ 28 0xa8978456789a3456789234567890),ġ 384 268 137 Ĺ,Ģ 384 268 137 (ĝ 43 0xa89a786756784567834567892345671234501234567),ġ 384 268 145 Ĺ,Ģ 384 268 145 (ĝ 42 0xa89a78675678456783456782345671234560123456),ġ 384 274 146 (ĝ 29 0xa9a89a789a6789a56789a456789a2),Ģ 384 274 148 (ĝ 28 0xa9a89a7896789a56789a456789a2),Ģ 384 276 145 (ĝ 26 0xa989a789a6789a56789456789a),ġ 388 258 134 (ĝ 32 0x9a878967856745634523412345601234),ġ 388 260 137 (ĝ 25 0x9a896789a4534562341201234),Ģ 388 260 145 ĺ,Ģ 388 264 137 (ĝ 28 0xa9a89a7896789a56789a456789a1),ġ 388 268 137 (ĝ 4 0xa821),ġ 388 268 145 ı,Ģ 388 268 145 ī,ġ 388 274 146 ķ,Ģ 388 274 148 (ĝ 29 0xa9a89a7896789a56789a456789a12),Ģ 388 276 145 ĺ,ġ 392 258 134 (ĝ 23 0x9a896789a45345234120123),ġ 392 260 137 (ĝ 30 0x9a8789678567456345234123450123),ġ 392 268 137 (ĝ 7 0xa864212),ġ 392 268 145 ĸ,ġ 392 274 146 ĳ,([15,304,164,162,82,3,2,9,1,1,1,0],ĝ 33 0xa9786756345623456789123456789a012),(15::304::196::138::73::1::6::Ġ,ĝ 6 0xa82312),(15::584::392::268::145::Ğ,ĝ 2 0x75)]
def ľ (g : γ) : γ := (Ľ.find? (fun p => p.1 == g)).map Prod.snd |>.getD []
def Ŀ (g : γ) : γ := Đ (ľ g) g
lemma ŀ {V : Type*} (G : η V) [ε G.Adj] (l : δ V) :
    ∃ l', l'.Perm l ∧ Û G l' = Ŀ (Û G l) := Ĕ G _ l
def Ł (k d : ℕ) (b a : γ) : Prop :=
  a.length = d ∧ (∀ x ∈ a, x ∈ á k d b) ∧ à k (ß b) a = true
lemma ł {V : Type*} [ζ V] (G : η V) [ε G.Adj]
    {B : θ V} {l : δ V} (b : l.Nodup) (a : l.toFinset = B) :
    2 * ė (Û G l) = ∑ x ∈ B, Ö G B x := by
  have c : Þ (Û G l) = l.map (Ö G B) := by
    rw [ò]; exact Ì fun x _ => by rw [ó G b, a]
  have := Ę (Û G l); rw [c, ← List.sum_toFinset _ b, a] at this; exact this.symm
lemma Ń {V : Type*} [ζ V] (G : η V) [ε G.Adj]
    {B : θ V} (r : V) (b a : δ V) (d : Ù G B 6)
    (k : (r :: b ++ a).Nodup) (c : (r :: b ++ a).toFinset = B)
    (f : ∀ x ∈ a, ¬ G.Adj r x) : Ù G a.toFinset 5 := fun S l m => by
  have j : r ∉ a.toFinset := by simp only [List.mem_toFinset]; have := (Ξ k).1; simp [List.mem_append] at this; exact this.2
  have i : r ∉ S := fun h => j (l h)
  have := d (insert r S) (insert_subset (c ▸ ω (.head _))
    (l.trans fun x g => c ▸ ω (.tail _ (List.mem_append_right _ (Γ g)))))
    (by rw [coe_insert, isClique_insert_of_notMem i]; exact ⟨m, fun x g => ⟨fun e => i (e ▸ g), f x (Γ (l g))⟩⟩)
  rw [Ã i] at this; omega
lemma ń {V : Type*} [ζ V] (G : η V) [ε G.Adj]
    (k : (Ð G) 3) (A : θ V) (l : A.Nonempty) (j : ℕ) (v : Ù G A 6)
    (L : A.Nonempty → ∃ x ∈ A, Ö G A x ≤ j) :
    ∃ (r : V) (b a : δ V) (d : ℕ),
      (r :: b ++ a).Nodup ∧ (r :: b ++ a).toFinset = A ∧
      (∀ x ∈ b, G.Adj r x) ∧ (∀ x ∈ a, ¬ G.Adj r x) ∧
      b.length = d ∧ d ≤ j ∧
      (è G a b).Pairwise (· ≤ ·) ∧
      Û G a ∈ ç Ŀ 5 (A.card - 1 - d) 4 ∧
      Ł 6 d (Û G a) (è G a b) ∧
      Û G (r :: b ++ a) = ã (è G a b) (Û G a) := by
  obtain ⟨r, M, g⟩ := A.exists_min_image (Ö G A) l
  let N := A.filter (G.Adj r); let B := A \ insert r N; let d := N.card
  obtain ⟨q, m, _, o, C⟩ := ą G k A 5 v r M
  have hu' : d ≤ j := by obtain ⟨x, h, O⟩ := L l; exact (g x h).trans O
  obtain ⟨a, p, I, E⟩ := ć G k Ŀ (ŀ G) 5 B 4 m
    (by rintro ⟨x, h⟩; have := m (B.filter (G.Adj x)) (Í ..) (û G k B x); exact ⟨x, h, by dsimp only [Ö]; omega⟩)
  obtain ⟨b, n, D, i⟩ := Ă G N a
  obtain ⟨c, e, J, f, z⟩ := C b a n p D I
  have K : b.length = d := by rw [← Ω n, D]
  have P : ∀ s ∈ è G a b, s ∈ á 6 d (Û G a) := fun s u => by
    obtain ⟨x, h, rfl⟩ := Δ u
    have F : x ∈ N := D ▸ ω h
    have R := g x (Í _ _ F); have Q := v (A.filter (G.Adj x)) (Í ..) (û G k A x)
    have S := (o x F).2
    have t := ù G a p (a.toFinset.filter (G.Adj x)) (Í ..) (û G k _ x)
    change Ú (a.map fun y => decide (G.Adj x y)) ∈ _; rw [ø]
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨t, by simp [I]; dsimp only [d, N, B, Ö] at *; omega⟩, rfl⟩
  have w := ü G A 6 v b a (Ξ c).2
    (fun x h => e ▸ ω (.tail _ (Γ h))) z
  have hBc' : A.card - 1 - d = B.card := by dsimp only [d, N, B] at *; omega
  exact ⟨r, b, a, d, c, e, J, f, K, hu', i,
    by simpa only [hBc'] using E, ⟨by simp [è, K], P, w⟩, ā G r b a J f k⟩
def Ņ : γ := [15, 560, 388, 274, 146, 3, 2, 6, 3, 2, 2, 1, 0]
def ņ : γ := [7, 24, 130, 145, 3, 2, 6, 3, 2, 2, 1, 0]
def Ň : γ := [7, 24, 146, 145, 3, 2, 6, 3, 2, 2, 1, 0]
def ň : γ := [7, 24, 194, 145, 3, 2, 6, 3, 2, 2, 1, 0]
def ŉ : γ := [7, 280, 146, 145, 3, 2, 6, 3, 2, 2, 1, 0]
def Ŋ : γ := [7, 280, 194, 137, 3, 2, 6, 3, 2, 2, 1, 0]
def ŋ : γ := [7, 24, 98, 137, 3, 12, 9, 3, 2, 2, 1, 0]
def Ō : γ := [7, 132, 268, 137, 3, 12, 9, 3, 2, 2, 1, 0]
def ō : γ := [7, 196, 268, 137, 3, 12, 9, 3, 2, 2, 1, 0]
def Ŏ : γ := [7, 388, 258, 134, 3, 12, 9, 3, 2, 2, 1, 0]
def ŏ : γ := [7, 388, 268, 137, 3, 12, 9, 3, 2, 2, 1, 0]
def Ő : γ := [15, 296, 196, 140, 73, 1, 6, 3, 2, 2, 1, 0]
def ő : γ := [15, 352, 196, 146, 82, 3, 10, 10, 1, 0, 1, 0]
def Œ : δ (γ) := [ņ, Ň, ň, ŉ, Ŋ, ŋ, Ō, ō, Ŏ, ŏ, Ő, ő]
set_option maxRecDepth 24000 in set_option maxHeartbeats 30000000 in
theorem œ : (ç Ŀ 5 13 4).all (fun b => decide (b = Ņ)) = true := by decide +kernel
set_option maxRecDepth 24000 in set_option maxHeartbeats 30000000 in
theorem Ŕ : (ç Ŀ 5 12 4).all (fun b => decide (b ∈ Œ)) = true := by decide +kernel
lemma ŕ (l : δ κ) : Ú l < 2 ^ l.length := by
  induction l with
  | nil => simp [Ú]
  | cons b l a => cases b <;> simp [Ú, pow_succ] <;> omega
def Ŗ : ℕ → ℕ → δ (ℕ × ℕ) → δ ((ℕ × ℕ) × ℕ)
  | _, _, [] => []
  | 0, _, p :: ps => (p, 1) :: Ŗ 0 0 ps
  | base, v, p :: ps =>
    let w := v % base
    let a := Ŗ base (v / base) ps
    if w == 0 then a else (p, w) :: a
lemma ŗ (a v : ℕ) (d : δ (ℕ × ℕ)) :
    ∀ w ∈ Ŗ a v d, w.1 ∈ d := by
  induction d generalizing v with
  | nil => intro _ h; cases a <;> simp [Ŗ] at h
  | cons p d e =>
    cases a with
    | zero =>
      intro w c; simp [Ŗ] at c
      rcases c with rfl | h; exact .head _; exact .tail _ (e 0 w h)
    | succ b =>
      intro w c; simp only [Ŗ] at c
      split at c
      · exact .tail _ (e (v / (b + 1)) w c)
      · rcases Λ c with rfl | h; exact .head _; exact .tail _ (e (v / (b + 1)) w h)
def Ř : δ ((ℕ × ℕ) × ℕ) → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | (p, w) :: ws, x, acc => Ř ws x (if x &&& p.1 == 0 then acc + w else acc)
def ř (k : ℕ) : δ ((ℕ × ℕ) × ℕ) → ℕ → ℕ
  | [], acc => acc
  | (p, w) :: ws, acc => ř k ws (acc + (k - 1 - p.2) * w)
lemma Ś (W : δ ((ℕ × ℕ) × ℕ)) (x a : ℕ) : Ř W x a = a + Ř W x 0 := by
  induction W generalizing a with
  | nil => simp [Ř]
  | cons c d b =>
    rcases c with ⟨p, w⟩; simp only [Ř, Nat.zero_add]; split
    · rw [b, b (a := w)]; omega
    · rw [b]
lemma ś (k : ℕ) (W : δ ((ℕ × ℕ) × ℕ)) (a : ℕ) : ř k W a = a + ř k W 0 := by
  induction W generalizing a with
  | nil => simp [ř]
  | cons c d b =>
    rcases c with ⟨p, w⟩; simp only [ř, Nat.zero_add]; rw [b, b (a := (k - 1 - p.2) * w)]; omega
lemma Ŝ (b : (ℕ × ℕ) × ℕ) (W : δ ((ℕ × ℕ) × ℕ)) (a : γ) :
    (a.map (fun x => Ř (b :: W) x 0)).sum =
      (a.filter (fun x => x &&& b.1.1 == 0)).length * b.2 + (a.map (fun x => Ř W x 0)).sum := by
  induction a with
  | nil => simp
  | cons x a c =>
    rcases b with ⟨p, w⟩
    simp only [Á, List.sum_cons, List.filter_cons]
    change Ř ((p, w) :: W) x 0 + (a.map (fun y => Ř ((p, w) :: W) y 0)).sum = _
    rw [c]; simp only [Ř]
    by_cases h : (x &&& p.1 == 0) = true
    · simp only [h, ↓reduceIte, Nat.zero_add, À, Nat.succ_mul]
      rw [Ś W x w]; omega
    · simp only [h, υ, ↓reduceIte]; omega
lemma ŝ (k : ℕ) (b e : γ) (W : δ ((ℕ × ℕ) × ℕ))
    (a : ∀ w ∈ W, w.1 ∈ ß b) (d : à k (ß b) e = true) :
    (e.map (fun x => Ř W x 0)).sum ≤ ř k W 0 := by
  induction W with
  | nil =>
    have j : ∀ l : γ, (l.map (fun x => Ř [] x 0)).sum = 0 := by
      intro l; induction l with | nil => rfl | cons _ _ c => simp only [Á, List.sum_cons, Ř]; exact (Nat.zero_add _).trans c
    simp [ř, j]
  | cons g W c =>
    rcases g with ⟨p, w⟩
    have m := Nat.blt_eq.mp (χ d p (a (p, w) (.head _)))
    have i := Nat.mul_le_mul_right w (show (e.filter (fun x => x &&& p.1 == 0)).length ≤ k - 1 - p.2 by omega)
    have f := c (fun t h => a t (.tail _ h))
    rw [Ŝ, ř, ś]; dsimp only at *; omega
lemma Ş (b : γ) (e d : ℕ) (W : δ ((ℕ × ℕ) × ℕ)) (a : γ)
    (h : ∀ x ∈ a, d ≤ Ü b.length x * e + Ř W x 0) :
    a.length * d ≤ (a.map (Ü b.length)).sum * e + (a.map (fun x => Ř W x 0)).sum := by
  induction a with
  | nil => simp
  | cons c a f =>
    have i := f (fun x g => h x (.tail _ g)); have j := h c (.head _)
    simp only [À, Nat.succ_mul, Á, List.sum_cons, Nat.add_mul]; omega
def ş (g : γ) (b v e d f c : ℕ) : κ :=
  let a := ß g
  let h := a.filter (fun p => p.2 == 5)
  let W := Ŗ b v h
  a.all (fun p => Nat.ble 6 p.2 || Nat.ble c (p.2 * e) || Nat.ble c (p.2 * e + Ř W p.1 0)) &&
    Nat.blt (f * e + ř 7 W 0) (d * c)
lemma Š (g i : γ) (a v z d q A : ℕ)
    (n : ş g a v z d q A = true)
    (m : i.length = d) (o : (i.map (Ü g.length)).sum ≤ q)
    (l : ∀ x ∈ i, ∃ k < 6, (x, k) ∈ ß g)
    (t : à 7 (ß g) i = true) : False := by
  obtain ⟨e, f⟩ := σ n
  let c := ß g; let s := c.filter (fun p => p.2 == 5); let W := Ŗ a v s
  have j : ∀ w ∈ W, w.1 ∈ ß g := fun w C => (Θ (ŗ a v s w C)).1
  have D := ŝ 7 g i W j t
  have u := Ş g z A W i (fun x B => by
    obtain ⟨k, F, b⟩ := l x B
    have y : Ü g.length x = k := ú g (x, k) b
    have r := χ e (x, k) b
    have G : Nat.ble 6 k = false := by by_contra h; rw [φ, Nat.ble_eq] at h; omega
    simp only [G, Bool.false_or, Bool.or_eq_true, Nat.ble_eq] at r
    dsimp only [W, s, c] at *; rw [y]; rcases r with r | r <;> omega)
  have I := Nat.mul_le_mul_right z o
  have E := Nat.blt_eq.mp f
  dsimp only [W, s, c] at *; rw [m] at u; omega
def š : γ → κ
  | [] => true
  | [_] => true
  | x :: y :: t => Nat.ble x y && š (y :: t)
lemma Ţ (l : γ) (h : š l = true) : l.Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp
  | cons x e f =>
    cases e with
    | nil => simp
    | cons y g =>
      obtain ⟨b, a⟩ := σ h
      have c := f a
      refine List.pairwise_cons.mpr ⟨fun z d => ?_, c⟩
      rcases Λ d with rfl | d
      · exact È b
      · exact Nat.le_trans (È b) ((Φ c).1 z d)
def ţ (x : ℕ) : γ → γ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: ţ x ys
def Ť : γ → γ
  | [] => []
  | x :: xs => ţ x (Ť xs)
lemma ť (x : ℕ) (a : γ) : (ţ x a).Perm (x :: a) := by
  induction a with
  | nil => rfl
  | cons y b c =>
    simp only [ţ]; split_ifs
    · rfl
    · exact (List.Perm.cons y c).trans (List.Perm.swap x y b)
lemma Ŧ (a : γ) : (Ť a).Perm a := by
  induction a with
  | nil => rfl
  | cons x a b => exact (ť x _).trans (List.Perm.cons x b)
lemma ŧ (x : ℕ) (b : γ) (h : b.Pairwise (· ≤ ·)) : (ţ x b).Pairwise (· ≤ ·) := by
  induction b with
  | nil => simp [ţ]
  | cons y c d =>
    simp only [ţ]; split_ifs with hxy
    · exact List.pairwise_cons.mpr ⟨fun z a => by rcases Λ a with rfl | a; exact hxy; exact Nat.le_trans hxy ((Φ h).1 z a), h⟩
    · refine List.pairwise_cons.mpr ⟨fun z a => ?_, d (Φ h).2⟩
      have := (ť x c).subset a
      rcases Λ this with rfl | a; omega; exact (Φ h).1 z a
lemma Ũ (a : γ) : (Ť a).Pairwise (· ≤ ·) := by
  induction a with | nil => simp [Ť] | cons x a b => exact ŧ x _ b
def ũ (n : ℕ) (a : δ (γ)) (S : δ (γ)) : δ (γ) :=
  (S ++ S.flatMap (fun b => a.map (fun g => Ť (b.map (đ n g))))).eraseDups
def Ū : ℕ → ℕ → δ (γ) → δ (γ) → δ (γ)
  | 0, _, _, S => S
  | k + 1, n, gens, S => ũ n gens (Ū k n gens S)
lemma ū (b n : ℕ) (c a : δ (γ)) (g : ∀ d ∈ a, d.Pairwise (· ≤ ·)) :
    ∀ d ∈ Ū b n c a, d.Pairwise (· ≤ ·) := by
  induction b with
  | zero => exact g
  | succ k f =>
    intro d e
    rcases List.mem_append.mp (List.mem_eraseDups.mp e) with h | h
    · exact f d h
    · obtain ⟨_, _, i⟩ := List.mem_flatMap.mp h
      obtain ⟨_, _, rfl⟩ := Δ i
      exact Ũ _
lemma Ŭ {V : Type*} [ζ V] (G : η V) [ε G.Adj]
    (Y : (Ð G) 3) (r : V) (b : γ) (q : δ (γ))
    (C : ∀ g ∈ q, Đ g.reverse b = b)
    (m : δ (γ)) (A : ∀ F ∈ m, F.Pairwise (· ≤ ·))
    (w : ℕ) (F : γ) (u : F ∈ Ū w b.length q m) :
    ∀ (a c : δ V),
      (r :: a ++ c).Nodup →
      (∀ x ∈ a, G.Adj r x) → (∀ x ∈ c, ¬ G.Adj r x) →
      Û G c = b → è G c a = F →
      ∃ M : δ V, M.Perm (r :: a ++ c) ∧
        ∃ y ∈ m, Û G M = ã y b := by
  induction w generalizing F with
  | zero =>
    intro a c _ N n L t
    exact ⟨r :: a ++ c, .refl _, F, u, by rw [← L, ← t]; exact ā G r a c N n Y⟩
  | succ k T =>
    intro a c B N n L t
    rcases List.mem_append.mp (List.mem_eraseDups.mp u) with h | h
    · exact T F h a c B N n L t
    · obtain ⟨j, v, S⟩ := List.mem_flatMap.mp h
      obtain ⟨g, Z, rfl⟩ := Δ S
      obtain ⟨d, i, E, R⟩ := ē G g.reverse c a
      have D : c.length = b.length := by rw [← ë G c, L]
      have hbenc' : Û G d = b := by rw [E, L, C g Z]
      obtain ⟨e, K, s, o⟩ := Ă G a.toFinset d
      have Q : a.Nodup := (List.nodup_append.mp (Ξ B).2).1
      have f : e.Perm a := (List.perm_ext_iff_of_nodup K Q).mpr (fun x => by
        rw [← List.mem_toFinset, s, List.mem_toFinset])
      have hnd' : (r :: e ++ d).Nodup :=
        ((List.Perm.cons r (f.append i)).nodup_iff).mpr B
      have ha' : ∀ x ∈ e, G.Adj r x := fun x O => N x (f.subset O)
      have hnot' : ∀ x ∈ d, ¬ G.Adj r x := fun x O => n x (i.subset O)
      have l : (è G d e).Perm j := by
        have X : (è G d e).Perm (è G d a) := f.map _
        have W : (è G c a).Perm (j.map (đ b.length g)) := t ▸ Ŧ _
        have U : (è G d a).Perm ((j.map (đ b.length g)).map (đ b.length g.reverse)) := by
          rw [R, D]; exact W.map _
        have J : (j.map (đ b.length g)).map (đ b.length g.reverse) = j := by
          rw [List.map_map]; simp [Function.comp_def, Ē]
        exact X.trans (J ▸ U)
      have p : è G d e = j :=
        l.eq_of_pairwise (fun _ _ _ _ Ὃ S => Nat.le_antisymm Ὃ S) o (ū k b.length q m A j v)
      obtain ⟨M, P, y, I, z⟩ := T j v e d hnd' ha' hnot' hbenc' p
      exact ⟨M, P.trans (List.Perm.cons r (f.append i)), y, I, z⟩
def ŭ {α : Type} (f : α → δ α → κ) : δ α → κ
  | [] => true
  | x :: xs => f x (x :: xs) && ŭ f xs
lemma Ů {α : Type} (c : α → ℕ) (f : α → δ α → κ) (L : δ α)
    (e : ∀ a ∈ L, ∀ b ∈ L, c a = c b → a = b)
    (o : L.Pairwise (fun a b => c a ≤ c b))
    (l : ŭ f L = true) {x : α} (w : x ∈ L) :
    ∃ t, f x t = true ∧ t.Pairwise (fun a b => c a ≤ c b) ∧
      (∀ y ∈ L, c x ≤ c y → y ∈ t) ∧ (∀ y ∈ t, y ∈ L) := by
  induction L with
  | nil => simp at w
  | cons a C z =>
    obtain ⟨q, h⟩ := σ l
    rcases Λ w with rfl | d
    · exact ⟨x :: C, q, o, fun y g _ => g, fun y g => g⟩
    · obtain ⟨t, p, n, k, j⟩ := z (fun u B v A => e u (.tail _ B) v (.tail _ A))
        (Φ o).2 h d
      refine ⟨t, p, n, ?_, fun y g => .tail _ (j y g)⟩
      intro y g i
      rcases Λ g with rfl | m
      · have s := (Φ o).1 x d
        have r : y = x := e y (.head _) x (.tail _ d) (Nat.le_antisymm s i)
        rw [r]; exact k x d (Nat.le_refl _)
      · exact k y m i
def ů (d a : ℕ) (b e : γ) : δ (ℕ × ℕ × γ) :=
  (Ť (á 6 d b)).filterMap fun x =>
    let c := Ü b.length x
    if Nat.ble c a then some (x, c, e.filter fun s => x &&& s == 0) else none
lemma Ű {α : Type} (g : ℕ → Option (ℕ × α)) (f : ∀ x p, g x = some p → p.1 = x)
    (l : γ) (c : l.Pairwise (· ≤ ·)) : (l.filterMap g).Pairwise (fun a b => a.1 ≤ b.1) := by
  induction l with
  | nil => simp
  | cons x j e =>
    simp only [List.filterMap_cons]
    cases hx : g x with
    | none => exact e (Φ c).2
    | some p =>
      refine List.pairwise_cons.mpr ⟨fun q i => ?_, e (Φ c).2⟩
      obtain ⟨y, h, d⟩ := List.mem_filterMap.mp i
      rw [f x p hx, f y q d]; exact (Φ c).1 y h
lemma ű (d e : ℕ) (b g : γ) :
    (∀ a ∈ ů d e b g, ∀ c ∈ ů d e b g, a.1 = c.1 → a = c) ∧
    (ů d e b g).Pairwise (fun a c => a.1 ≤ c.1) ∧
    (∀ x, x ∈ á 6 d b → Ü b.length x ≤ e → (x, Ü b.length x, g.filter fun s => x &&& s == 0) ∈ ů d e b g) := by
  let j : ℕ → Option (ℕ × ℕ × γ) := fun a =>
    let c := Ü b.length a
    if Nat.ble c e then some (a, c, g.filter fun s => a &&& s == 0) else none
  have f : ∀ a p, j a = some p → p = (a, Ü b.length a, g.filter fun s => a &&& s == 0) := fun a p h => by simp only [j] at h; split at h <;> simp_all
  refine ⟨fun a q c o i => ?_, Ű j (fun a p h => by rw [f a p h]) _ (Ũ _),
    fun x n k => List.mem_filterMap.mpr ⟨x, (Ŧ _).mem_iff.mpr n, by simp [k]⟩⟩
  obtain ⟨m, _, t⟩ := List.mem_filterMap.mp q; obtain ⟨l, _, r⟩ := List.mem_filterMap.mp o
  have v := f m a t; have u := f l c r; subst v; subst u; simp at i; subst i; rfl
def Ų (c : ℕ) (b : γ) (K : δ (γ)) : κ :=
  let h := ((ß b).filter fun p => p.2 == 4).map Â
  let d := c - 2 - ė b
  ŭ (fun f g =>
    let a := d - f.2.1
    g.all fun e =>
      if Nat.blt a e.2.1 then true else
      if f.2.2.any (fun s => e.1 &&& s == 0) then true else
      K.contains [f.1, e.1]) (ů 2 d b h)
def ų (h : ℕ) (b : γ) (K : δ (γ)) : κ :=
  let i := ß b
  let o := (i.filter fun p => p.2 == 4).map Â
  let q := (i.filter fun p => p.2 == 3).map Â
  let k := h - 3 - ė b
  ŭ (fun g n =>
    let j := q.filter fun s => g.1 &&& s == 0
    let a := k - g.2.1
    ŭ (fun e m =>
      if Nat.blt a e.2.1 then true else
      if g.2.2.any (fun s => e.1 &&& s == 0) then true else
      let c := g.2.2 ++ e.2.2
      let d := j.filter fun s => e.1 &&& s == 0
      let f := a - e.2.1
      m.all fun l =>
        if Nat.blt f l.2.1 then true else
        if d.any (fun s => l.1 &&& s == 0) then true else
        if c.any (fun s => l.1 &&& s == 0) then true else
        K.contains [g.1, e.1, l.1]) n) (ů 3 (k - 4) b o)
lemma Ŵ (e : ℕ) (b : γ) (K : δ (γ)) (v : Ų e b K = true)
    (l : γ) (u : Ł 6 2 b l) (k : l.Pairwise (· ≤ ·))
    (E : ė (ã l b) ≤ e) : l ∈ K := by
  obtain ⟨f, j, D⟩ := u
  obtain ⟨x, y, rfl⟩ : ∃ x y, l = [x, y] := by
    cases l with | nil => simp at f | cons a t => cases t with | nil => simp at f | cons c I => cases I with | nil => exact ⟨a, c, rfl⟩ | cons _ _ => simp at f
  rw [Ĝ] at E; simp only [À, List.length_nil, Á, List.map_nil, List.sum_cons, List.sum_nil] at E
  let G := ((ß b).filter fun p => p.2 == 4).map Â; let d := e - 2 - ė b
  obtain ⟨q, B, i⟩ := ű 2 d b G
  obtain ⟨M, A, _, r, _⟩ := Ů Â _ _ q B v (i x (j x (by simp)) (by dsimp only [d]; omega))
  have F := χ A _ (r _ (i y (j y (by simp)) (by dsimp only [d]; omega)) (by simpa using k))
  have g : Nat.blt (d - Ü b.length x) (Ü b.length y) = false := by by_contra h; rw [φ, Nat.blt_eq] at h; dsimp only [d] at h; omega
  have o : (G.filter fun s => x &&& s == 0).any (fun s => y &&& s == 0) = false := by
    by_contra h; rw [φ] at h
    obtain ⟨s, J, w⟩ := ψ h; obtain ⟨m, z⟩ := Θ J
    obtain ⟨p, L, rfl⟩ := Δ m; obtain ⟨n, C⟩ := Θ L
    have := Nat.blt_eq.mp (χ D p n); simp [z, w, Ç C] at this
  dsimp only [d] at g; simp only [g, o, υ, ↓reduceIte] at F
  exact List.contains_iff_mem.mp F
lemma ŵ (k : ℕ) (b : γ) (K : δ (γ)) (X : ų k b K = true)
    (M : γ) (W : Ł 6 3 b M) (g : M.Pairwise (· ≤ ·))
    (ὕ : ė (ã M b) ≤ k) : M ∈ K := by
  obtain ⟨j, f, U⟩ := W
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, M = [x, y, z] := by
    cases M with | nil => simp at j | cons a t => cases t with | nil => simp at j | cons c ὔ => cases ὔ with | nil => simp at j | cons d Ὕ => cases Ὕ with | nil => exact ⟨a, c, d, rfl⟩ | cons _ _ => simp at j
  rw [Ĝ] at ὕ; simp only [À, List.length_nil, Á, List.map_nil, List.sum_cons, List.sum_nil] at ὕ
  have ὢ := Ć 6 3 b x (f x (by simp)); have ὡ := Ć 6 3 b y (f y (by simp)); have ὠ := Ć 6 3 b z (f z (by simp))
  have Q : x ≤ y := by simp at g; exact g.1.1
  have O : y ≤ z := by simp at g; exact g.2
  let Y := ((ß b).filter fun p => p.2 == 4).map Â; let Ὓ := ((ß b).filter fun p => p.2 == 3).map Â; let e := k - 3 - ė b
  obtain ⟨A, Ὅ, r⟩ := ű 3 (e - 4) b Y
  obtain ⟨Ὗ, Ὃ, D, B, m⟩ := Ů Â _ _ A Ὅ X (r x (f x (by simp)) (by dsimp only [e]; omega))
  have P := B _ (r y (f y (by simp)) (by dsimp only [e]; omega)) Q
  have N := B _ (r z (f z (by simp)) (by dsimp only [e]; omega)) (Nat.le_trans Q O)
  obtain ⟨ὔ, R, _, V, _⟩ := Ů Â _ Ὗ (fun a ὤ c ὣ => A a (m a ὤ) c (m c ὣ)) D Ὃ P
  have i : ∀ a Z : ℕ, (a = x ∧ Z = y ∨ a = x ∧ Z = z ∨ a = y ∧ Z = z) →
      ∀ s ∈ Y, (a &&& s == 0) = true → (Z &&& s == 0) = true → False := fun a Z G s S J I => by
    obtain ⟨p, ὒ, rfl⟩ := Δ S; obtain ⟨q, ὐ⟩ := Θ ὒ
    have F := Nat.blt_eq.mp (χ U p q); have ὓ := Ç ὐ
    rcases G with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [J, I, ὓ] at F; omega
    · cases l : (y &&& p.1 == 0) <;> simp [J, I, l, ὓ] at F
    · cases C : (x &&& p.1 == 0) <;> simp [J, I, C, ὓ] at F
  have o : Nat.blt (e - Ü b.length x) (Ü b.length y) = false := by by_contra h; rw [φ, Nat.blt_eq] at h; dsimp only [e] at h; omega
  have v : (Y.filter fun s => x &&& s == 0).any (fun s => y &&& s == 0) = false := by
    by_contra h; rw [φ] at h; obtain ⟨s, L, l⟩ := ψ h
    exact i x y (Or.inl ⟨rfl, rfl⟩) s (Θ L).1 (Θ L).2 l
  dsimp only [e] at o; simp only [o, v, υ, ↓reduceIte] at R
  have ὖ := χ R _ (V _ N O)
  have n : Nat.blt (e - Ü b.length x - Ü b.length y) (Ü b.length z) = false := by by_contra h; rw [φ, Nat.blt_eq] at h; dsimp only [e] at h; omega
  have w : ((Ὓ.filter fun s => x &&& s == 0).filter fun s => y &&& s == 0).any (fun s => z &&& s == 0) = false := by
    by_contra h; rw [φ] at h; obtain ⟨s, L, u⟩ := ψ h
    obtain ⟨Ὄ, l⟩ := Θ L; obtain ⟨T, C⟩ := Θ Ὄ
    obtain ⟨p, ὒ, rfl⟩ := Δ T; obtain ⟨q, ὑ⟩ := Θ ὒ
    have := Nat.blt_eq.mp (χ U p q); simp [C, l, u, Ç ὑ] at this
  have E : (Y.filter (fun s => x &&& s == 0) ++ Y.filter (fun s => y &&& s == 0)).any (fun s => z &&& s == 0) = false := by
    by_contra h; rw [φ] at h; obtain ⟨s, L, u⟩ := ψ h
    rcases List.mem_append.mp L with Ὑ | ὗ
    · exact i x z (Or.inr (Or.inl ⟨rfl, rfl⟩)) s (Θ Ὑ).1 (Θ Ὑ).2 u
    · exact i y z (Or.inr (Or.inr ⟨rfl, rfl⟩)) s (Θ ὗ).1 (Θ ὗ).2 u
  dsimp only [e] at n; dsimp only [Ὓ] at w; simp only [n, w, E, υ, ↓reduceIte] at ὖ
  exact List.contains_iff_mem.mp ὖ
def Ŷ (a b c v e d : ℕ) : γ × ℕ × ℕ × ℕ × ℕ := ([a, b, c], 2, v, e, d)
def ŷ (a b c v e d : ℕ) : γ × ℕ × ℕ × ℕ × ℕ := ([a, b, c], 4, v, e, d)
def Ÿ (a b c e d : ℕ) : γ × ℕ × ℕ × ℕ × ℕ := ([a, b, c], 0, 0, e, d)
def Ź (d c a : ℕ) (b : γ) (t : γ × ℕ × ℕ × ℕ × ℕ) : κ :=
  let g := ã t.1 b
  Nat.ble d (ė g) && ş g t.2.1 t.2.2.1 t.2.2.2.1 c (a - ė g) t.2.2.2.2
def ź (a : ℕ) (s : γ × δ (γ) × ℕ × δ (γ × ℕ × ℕ × ℕ × ℕ)) : κ :=
  s.2.1.all (fun g => Đ g.reverse s.1 == s.1) &&
  (s.2.2.2.map Â).all š &&
  ų a s.1 (Ū s.2.2.1 s.1.length s.2.1 (s.2.2.2.map Â))
def Ż : δ (γ) := [ĝ 8 0x23579b12, ĝ 35 0x13578ab2479a6895784673562451342310]
def ż : δ (γ × ℕ × ℕ × ℕ × ℕ) := [([1, 30], 0, 0x0, 11, 56), ([6, 2113], 2, 0xd7f07ead3ffffbffc7fbd, 8, 41)]
def Ž : δ (γ) := [ĝ 15 0x34579a23489237, ĝ 32 0x12356789a02456789567845675645321]
def ž : δ (γ × ℕ × ℕ × ℕ × ℕ) := [Ŷ 14 129 801 0xf78f24e0c79b6ffebf66eff 6 37, Ŷ 14 145 801 0x1ed3d9b8bdfffffffefff 8 43, Ŷ 14 193 769 0x77ada4a2d2ceffef93ff6b7 8 42, Ŷ 14 193 785 0xfb3d16a44f3ffefdff9ff 10 47, Ŷ 14 193 801 0x2f4364bfdffffffffcfff 8 43, Ŷ 14 513 2241 0x7ebfc4b2ef8fbfefd7177ff 8 44, Ŷ 14 529 2241 0x1fcd83a8d9fdfd7cff5ff 9 43, Ŷ 14 545 2177 0x39e70f3b48ff3ffebfffff 9 46, Ŷ 14 545 2193 0x3eca3d9aabdfbfffbfff 7 37, Ŷ 14 545 2241 0xde8a03fd7fdffffbdfff 8 41, Ŷ 14 769 1217 0xfcf59a81abfbf7fdf7ff 12 50, Ŷ 14 769 2241 0xf6f2988d97affbfe7fff 9 43, Ŷ 14 801 1153 0x7590e5a1babd7f5ff77a 8 39, Ŷ 14 801 2177 0xa2b2a6a4b593fefffb5e 8 38, Ŷ 14 1537 2241 0xaea9732b7efef7fffdff 8 40, Ŷ 14 1569 2177 0xbba8743b3dfbffffff7 8 40, Ÿ 129 142 801 11 54, Ŷ 129 142 804 0x11f0ce807b26b462febf 5 26, Ŷ 132 801 1169 0xfdf1142c4dd0ffcffbfdf 7 36, Ŷ 132 804 1169 0xdd5d1caf6fde6b0d6ffff 6 34, Ŷ 134 801 1153 0x3b38fd091f6dffffff7e 7 36, Ŷ 134 804 1153 0xa933decefff76bfffff 9 42, Ŷ 140 145 801 0xf9f804ea4e7bfffbe6fff 7 37, Ŷ 140 145 804 0xe91c8aea4f33ff6ff7fff 7 37]
def ſ : δ (γ) := [ĝ 52 0x123456789a012456789034567823456712345601234502413021]
def ό : δ (γ × ℕ × ℕ × ℕ × ℕ) := [Ŷ 6 1537 2145 0x3bbfb8f5fbdd6efffffe 7 39, Ŷ 10 1569 2081 0x1ebeb8fffeed1ef7dfb7 6 35, Ŷ 10 1569 2305 0x1cfffdbdffd477c7ffff 6 36, Ŷ 14 129 801 0xe39e5a9d21acffe33068f 6 30, Ŷ 14 193 769 0xebbf3b8726effefb3e67f 7 37, Ŷ 14 513 2241 0xf33fbb861afbbefdb79ff 7 37, Ŷ 14 545 2177 0x14bfb8b6afdf3de7ff5d 6 33, Ŷ 14 1537 2081 0x7fd6d569cef7ffdfff3 7 37, Ŷ 14 1537 2113 0xebfff8fffffffffffef 13 55, Ŷ 14 1569 2049 0x14bffdfbfce3fff7fe36 6 35, Ŷ 18 1569 2144 0x34bebdfdbfe1f5f7ffc7 6 35, Ŷ 33 1546 2178 0x3c3ffcf7ffdfbdffffbb 8 43, Ŷ 97 1026 2310 0x1daffebdbb7fff6fbf7bf 8 43, Ŷ 97 1034 2306 0x4bf7bf777dfffef7ffd 13 52, Ŷ 97 1538 2054 0x627f63e7fd7ff7efd7f 8 40, Ŷ 97 1546 2050 0x423ff3bf7f1fff6beaf5 8 40, Ŷ 146 1056 2340 0xd1977bf585efdfedebfff 10 48, Ŷ 146 1064 2336 0xec0debf254ff5fbefff7 9 43, Ŷ 146 1568 2084 0x6b8bffff71dbfeffd7f 12 49, Ŷ 146 1568 2144 0xeb03faff7cd3ff7fe5f 7 36, Ŷ 146 1576 2080 0x36c2ffff3f1beffdfffff 8 43, Ÿ 514 1569 2113 10 50, Ÿ 518 1537 2113 10 50, Ŷ 1034 1057 2306 0x303ef9efbdec73f7ffff 6 35, Ŷ 1057 1546 2050 0x2bffb67bff7fc3bffd7 6 34]
def ύ : δ (γ) := [ĝ 3 0x28a, ĝ 33 0x34567823456712345612345012341230]
def ώ : δ (γ × ℕ × ℕ × ℕ × ℕ) := [Ÿ 14 129 801 11 54, Ŷ 14 193 769 0x69eed3a525edffff3feb9 6 34, Ŷ 14 257 1217 0x29fbdbbe24fafffd6c6df 7 37, Ŷ 14 289 1153 0x1d7234dfb6fd6bfbf97f 7 36, Ŷ 97 1026 2310 0xdf3affffaffef7fbd6ff 8 43, Ŷ 97 1034 2306 0x15cadffeafbffff7f9de 8 41, Ÿ 134 289 1153 10 50, Ŷ 1026 1121 2308 0xfe5efbf5adf9dffff7ff 12 52, Ŷ 1042 1120 2308 0xf08b7f717eeefcfffebf 12 49, Ÿ 1057 1154 2308 10 49]
def Ϗ : δ (γ) := [ĝ 11 0x3458a23423, ĝ 56 0x123456789a0123456789013456782345671234560123451340231201]
def ϐ : δ (γ × ℕ × ℕ × ℕ × ℕ) := [Ŷ 6 1537 2113 0x3fbbbff277fd7ffbffef 8 42]
def ϑ : δ (γ × δ (γ) × ℕ × δ (γ × ℕ × ℕ × ℕ × ℕ)) :=
  [(ņ, Ž, 4, ž), (Ň, ſ, 1, ό), (ň, ύ, 2, ώ),
   (ŉ, [], 0, []), (Ŋ, [], 0, []), (ŋ, Ϗ, 2, ϐ),
   (Ō, [], 0, []), (ō, [], 0, []), (Ŏ, [], 0, []), (ŏ, [], 0, []), (Ő, [], 0, []), (ő, [], 0, [])]
set_option maxRecDepth 100000 in set_option maxHeartbeats 100000000 in
theorem ϒ :
    (Ż.all (fun g => Đ g.reverse Ņ == Ņ) &&
     (ż.map Â).all š &&
     Ų 33 Ņ (Ū 8 Ņ.length Ż (ż.map Â)) &&
     ϑ.all (ź 33)) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 100000000 in
theorem ϓ : (ż.all (Ź 32 3 40 Ņ) && ž.all (Ź 32 3 40 ņ)) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 100000000 in
theorem ϔ : ό.all (Ź 32 3 40 Ň) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 100000000 in
theorem ϕ : (ώ.all (Ź 32 3 40 ň) && ϐ.all (Ź 32 3 40 ŋ)) = true := by decide +kernel
lemma ϖ {V : Type*} [ζ V] (G : η V) [ε G.Adj]
    (J : (Ð G) 3) {B : θ V} (r : V) (a c : δ V)
    (p : (r :: a ++ c).Nodup) (s : (r :: a ++ c).toFinset = B)
    (M : ∀ x ∈ a, G.Adj r x) (o : ∀ x ∈ c, ¬ G.Adj r x)
    (b : γ) (h : δ (γ)) (d : δ (γ × ℕ × ℕ × ℕ × ℕ)) (k j i e : ℕ)
    (L : Û G c = b) (z : h.all (fun g => Đ g.reverse b == b) = true)
    (w : (d.map Â).all š = true)
    (q : è G c a ∈ Ū k b.length h (d.map Â))
    (D : d.all (Ź j i e b) = true) :
    ∃ (l : δ V) (O v N I : ℕ), l.Nodup ∧ l.toFinset = B ∧ j ≤ ė (Û G l) ∧
      ş (Û G l) O v N i (e - ė (Û G l)) I = true := by
  obtain ⟨l, m, F, n, f⟩ := Ŭ G J r b h
    (fun g K => Ç (χ z g K))
    (d.map Â) (fun E C => Ţ E (χ w E C))
    k (è G c a) q a c p M o L rfl
  obtain ⟨t, u, rfl⟩ := Δ n
  obtain ⟨y, A⟩ := σ (χ D t u)
  exact ⟨l, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2, m.nodup_iff.mpr p, Ø m s,
    by rw [f]; exact È y, by rw [f]; exact A⟩
lemma ϗ : ϑ.all (fun s => s.2.2.2.all (Ź 32 3 40 s.1)) = true := by
  simp [ϑ, (σ ϓ).2, ϔ, (σ ϕ).1, (σ ϕ).2]
lemma Ϙ {V : Type*} [ζ V] (G : η V) [ε G.Adj]
    (E : (Ð G) 3) (B : θ V) (L : B.card = 16)
    (p : (∑ x ∈ B, Ö G B x) ≤ 66) (h : Ù G B 6)
    (D : B.Nonempty → ∃ x ∈ B, Ö G B x ≤ 3)
    (e : ∀ S : θ V, Ù G S 5 → S.card ≤ 13) :
    ∃ (q : δ V) (Q v P M : ℕ), q.Nodup ∧ q.toFinset = B ∧ 32 ≤ ė (Û G q) ∧
      ş (Û G q) Q v P 3 (40 - ė (Û G q)) M = true := by
  obtain ⟨r, b, a, d, g, c, J, j, _, N, i, k, l, y⟩ :=
    ń G E B (card_pos.mp (by omega)) 3 h D
  have C := (List.nodup_append.mp (Ξ g).2).2.1
  have I : a.length = 15 - d := by
    have O := congrArg Finset.card c
    simp only [Ω g, List.length_append, À] at O; omega
  have K : a.length ≤ 13 := by rw [← Ω C]; exact e _ (Ń G r b a h g c j)
  have m : ė (ã (è G a b) (Û G a)) ≤ 33 := by
    have := ł G g c; rw [y] at this; omega
  rcases (show d = 2 ∨ d = 3 by omega) with rfl | rfl
  · have F : Û G a = Ņ := Æ (χ œ _ (by simpa [L] using k))
    have A := σ (σ ϒ).1; have z := σ A.1
    exact ϖ G E r b a g c J j Ņ Ż ż 8 32 3 40 F z.1 z.2
      (Ŵ 33 Ņ _ A.2 _ (F ▸ l) i (F ▸ m)) (σ ϓ).1
  · have w : Û G a ∈ ϑ.map Â := Æ (χ Ŕ _ (by simpa [L] using k))
    obtain ⟨s, f, o⟩ := Δ w
    have n : s.1 = Û G a := o
    have u := σ (χ (σ ϒ).2 s f)
    have t := σ u.1
    exact ϖ G E r b a g c J j s.1 s.2.1 s.2.2.2 s.2.2.1 32 3 40 n.symm t.1 t.2
      (ŵ 33 s.1 _ u.2 _ (by rw [n]; exact l) i (by rw [n]; exact m)) (χ ϗ s f)
def ϙ : ℕ→γ→Option (γ)
  | _,[] => some []
  | m,d :: ds =>
    if m % 2==1 then
      if d==0 then none
      else (ϙ (m / 2) ds).map ((d - 1) :: ·)
    else (ϙ (m / 2) ds).map (d :: ·)
theorem Ϛ (m : ℕ) (ds : γ) :
    ϙ m (Ý m ds)=some ds:=by
  induction ds generalizing m with
  | nil => rfl
  | cons d ds ih =>
    simp only [Ý,ϙ]
    by_cases h : m % 2=1
    · simp [h,ih]
    · have h0 : m % 2=0:=by omega
      simp [h0,ih]
def ϛ : γ→γ→Option ℕ
  | [],[] => some 0
  | b :: bs,t :: ts =>
    if t==b then (ϛ bs ts).map (2*·)
    else if t==b+1 then (ϛ bs ts).map (2*·+1)
    else none
  | _,_ => none
theorem Ϝ (m : ℕ) (ds : γ) (hm : m < 2 ^ ds.length) :
    ϛ ds (Ý m ds)=some m:=by
  induction ds generalizing m with
  | nil =>
    simp only [List.length_nil,pow_zero] at hm
    have hm0 : m=0:=by omega
    subst hm0; rfl
  | cons d ds ih =>
    simp only [À,pow_succ'] at hm
    have hlt : m / 2 < 2 ^ ds.length:=by omega
    simp only [Ý,ϛ]
    by_cases h : m % 2=1
    · have hne : d+1≠d:=by omega
      simp only [h,beq_iff_eq,hne,↓reduceIte,ih (m / 2) hlt,Option.map_some]
      congr 1; omega
    · have h0 : m % 2=0:=by omega
      simp only [h0,Nat.add_zero,beq_self_eq_true,↓reduceIte,ih (m / 2) hlt,Option.map_some]
      congr 1; omega
def ϝ : γ→γ→γ
  | [],ds => ds
  | c :: cs,ds => Ý c (ϝ cs ds)
theorem Ϟ (m : ℕ) (xs ys : γ) :
    Ý (2 ^ xs.length*m) (xs++ys)=xs++Ý m ys:=by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih =>
    have hmul : 2 ^ (xs.length+1)*m=2*(2 ^ xs.length*m):=by rw [pow_succ']; ring
    have hmod : (2 ^ (xs.length+1)*m) % 2=0:=by rw [hmul]; omega
    have hdiv : (2 ^ (xs.length+1)*m) / 2=2 ^ xs.length*m:=by rw [hmul]; omega
    simp only [List.cons_append,À,Ý,hmod,Nat.add_zero,hdiv]
    rw [ih]
theorem ϟ (a b : γ) :
    (Þ (â a++b)).drop a.length=ϝ a (Þ b):=by
  induction a with
  | nil => simp [â,ϝ]
  | cons c a i =>
    let g:=(Þ (â a++b)).take a.length
    let h:=(Þ (â a++b)).drop a.length
    have f : (Þ (â a++b)).length=a.length+b.length:=by
      rw [ĕ,List.length_append,ě]
    have d : g.length=a.length:=by simp [g,List.length_take,f]
    have e : Þ (â a++b)=g++h:=(List.take_append_drop a.length _).symm
    change (Ü (â a++b).length (2 ^ a.length*c) ::
      Ý (2 ^ a.length*c) (Þ (â a++b))).drop (a.length+1)=Ý c (ϝ a (Þ b))
    rw [List.drop_succ_cons,e,← d,Ϟ,List.drop_append_of_le_length (le_refl _)]
    simp [h,i]
theorem Ϡ (cs b : γ) :
    (Þ (ã cs b)).drop (cs.length+1)=ϝ cs (Þ b):=by
  have hlen : (Þ (â cs++b)).length=cs.length+b.length:=by
    rw [ĕ,List.length_append,ě]
  have htake_len : ((Þ (â cs++b)).take cs.length).length=cs.length:=by
    rw [List.length_take]; omega
  have hdiv : ∀ (k : ℕ) (l1 l2 : γ),l1.length=k →
      (Ý (2 ^ k - 1) (l1++l2)).drop k=l2:=by
    intro k
    induction k with
    | zero =>
      intro l1 l2 hl1
      cases l1 with
      | nil =>
        have h0 : ∀ l : γ,Ý 0 l=l:=by
          intro l; induction l with | nil => rfl | cons _ _ ih => simp [Ý,ih]
        simp [h0]
      | cons _ _ => simp at hl1
    | succ k ih =>
      intro l1 l2 hl1
      cases l1 with
      | nil => simp at hl1
      | cons x l1 =>
        have hpow : 1 ≤ 2 ^ k:=Nat.one_le_two_pow
        have hd : (2 ^ (k+1) - 1) / 2=2 ^ k - 1:=by rw [pow_succ']; omega
        simp only [List.cons_append,Ý,List.drop_succ_cons,hd]
        exact ih l1 l2 (by simpa using hl1)
  simp only [ã,List.cons_append,Þ,List.drop_succ_cons]
  have hsplit : Þ (â cs++b) =
      (Þ (â cs++b)).take cs.length++(Þ (â cs++b)).drop cs.length :=
    (List.take_append_drop cs.length _).symm
  rw [hsplit,hdiv cs.length _ _ htake_len,ϟ]
def ϡ (a : ℕ) : γ→γ→κ
  | [],[] => true
  | b :: bs,t :: ts => (Nat.ble b t&&Nat.ble t (b+a))&&ϡ a bs ts
  | _,_ => false
def Ϣ (a m : ℕ) : γ→γ→κ
  | [],[] => true
  | b :: bs,t :: ts =>
    ((Nat.ble b t&&Nat.ble t (b+a))&&(!(t==b+a)||m % 2==1))&&Ϣ a (m / 2) bs ts
  | _,_ => false
theorem ϣ (cs ds : γ) :
    ϡ cs.length ds (ϝ cs ds)=true:=by
  induction cs generalizing ds with
  | nil =>
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.length_nil,ϝ,ϡ,Bool.and_eq_true,Nat.ble_eq] at ih ⊢
      exact ⟨⟨le_refl d,by omega⟩,ih⟩
  | cons c cs ih =>
    have hstep : ∀ (rem m : ℕ) (bs ts : γ),
        ϡ rem bs ts=true→ϡ (rem+1) bs (Ý m ts)=true:=by
      intro rem m bs ts h
      induction bs generalizing m ts with
      | nil => cases ts <;> simp_all [ϡ,Ý]
      | cons b bs ihb =>
        cases ts with
        | nil => simp [ϡ] at h
        | cons t ts =>
          simp only [ϡ,Bool.and_eq_true,Nat.ble_eq] at h
          simp only [Ý,ϡ,Bool.and_eq_true,Nat.ble_eq]
          exact ⟨⟨by omega,by omega⟩,ihb (m / 2) ts h.2⟩
    simpa [ϝ] using hstep cs.length c ds (ϝ cs ds) (ih ds)
theorem Ϥ (c : ℕ) (cs ds : γ) :
    Ϣ (cs.length+1) c ds (Ý c (ϝ cs ds))=true:=by
  have hfit:=ϣ cs ds
  have hstep : ∀ (rem m : ℕ) (bs ts : γ),
      ϡ rem bs ts=true→Ϣ (rem+1) m bs (Ý m ts)=true:=by
    intro rem m bs ts h
    induction bs generalizing m ts with
    | nil => cases ts <;> simp_all [ϡ,Ϣ,Ý]
    | cons b bs ihb =>
      cases ts with
      | nil => simp [ϡ] at h
      | cons t ts =>
        simp only [ϡ,Bool.and_eq_true,Nat.ble_eq] at h
        simp only [Ý,Ϣ,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
          beq_eq_false_iff_ne,beq_iff_eq,Nat.ble_eq]
        refine ⟨⟨⟨by omega,by omega⟩,?_⟩,ihb (m / 2) ts h.2⟩
        by_cases hm : m % 2=1
        · exact Or.inr hm
        · exact Or.inl (by omega)
  exact hstep cs.length c ds (ϝ cs ds) hfit
def ϥ (a : ℕ) : γ → γ → ℕ
  | b :: bs, t :: ts => Nat.bit (t == b + a) (ϥ a bs ts)
  | _, _ => 0
theorem Ϧ (d m : ℕ) (e c : γ)
    (h : Ϣ d m e c = true) : m &&& ϥ d e c = ϥ d e c := by
  induction e generalizing m c with
  | nil => cases c <;> simp [ϥ]
  | cons b e g =>
    cases c with
    | nil => simp [ϥ]
    | cons t c =>
      simp only [Ϣ, Bool.and_eq_true_iff, Bool.or_eq_true_iff, Bool.not_eq_true',
        beq_eq_false_iff_ne, beq_iff_eq] at h
      have tail := g (m / 2) c h.2
      have head : m = Nat.bit (m % 2 == 1) (m / 2) := by
        rw [î]
        rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm] <;> omega
      simp only [ϥ]
      conv_lhs => rw [head]
      rw [Nat.land_bit, tail]
      rcases h.1.2 with a | f
      · simp [beq_eq_false_iff_ne.mpr a]
      · simp [f]
def ϧ (a : ℕ) (b : γ→γ→δ (γ))
    (e : γ) : γ→δ (γ)
  | [] => []
  | c :: rest =>
    let take:=if c &&& a == a then
      match ϙ c e with
      | some d => (b (c :: rest) d).map (c :: ·)
      | none => []
    else []
    take++ϧ a b e rest
def Ϩ : ℕ→γ→γ→γ→δ (γ)
  | 0,_,base_d,tgt => if tgt==base_d then [[]] else []
  | 1,opts,base_d,tgt =>
    match ϛ base_d tgt with
    | some c => if opts.any (·==c) then [[c]] else []
    | none => []
  | rem+2,opts,base_d,tgt =>
    if !ϡ (rem+2) base_d tgt then []
    else ϧ (ϥ (rem+2) base_d tgt) (fun o t => Ϩ (rem+1) o base_d t) tgt opts
theorem ϩ (h : ℕ) (g : γ) (a : γ)
    (r : γ) (d : r.length=h)
    (j : ∀ x ∈ r,x ∈ g)
    (b : g.Pairwise (· ≤ ·))
    (n : r.Pairwise (· ≤ ·))
    (l : ∀ x ∈ r,x < 2 ^ a.length) :
    r ∈ Ϩ h g a (ϝ r a):=by
  induction h generalizing g r with
  | zero =>
    cases r with | nil => simp [Ϩ,ϝ] | cons _ _ => simp at d
  | succ h D =>
    cases h with
    | zero =>
      cases r with
      | nil => simp at d
      | cons c f =>
        cases f with
        | nil =>
          have v:=l c (by simp)
          have t:=j c (by simp)
          have y : g.any (·==c)=true:=List.any_eq_true.mpr ⟨c,t,beq_self_eq_true c⟩
          simp [Ϩ,ϝ,Ϝ c a v,y]
        | cons _ _ => simp at d
    | succ h =>
      cases r with
      | nil => simp at d
      | cons c f =>
        have w : ϡ (h+2) a (ϝ (c :: f) a)=true:=by
          have:=ϣ (c :: f) a; simpa [d] using this
        simp only [Ϩ,w,τ,υ,↓reduceIte]
        induction g with
        | nil => exact (List.not_mem_nil (j c (by simp))).elim
        | cons o u z =>
          have i:=Φ b
          have k:=Φ n
          have q:=j c (by simp)
          simp only [List.mem_cons] at q
          simp only [ϧ,List.mem_append]
          rcases q with rfl | e
          · left
            have B : Ϣ (h+2) c a (Ý c (ϝ f a))=true:=by
              have:=Ϥ c f a
              have hl' : f.length+1=h+2:=by simpa using d
              rwa [hl'] at this
            have m := Ϧ _ _ _ _ B
            simp only [ϝ, m, beq_self_eq_true, ↓reduceIte, Ϛ, List.mem_map]
            refine ⟨f,D (c :: u) f (by simpa using d)
              (fun x s => j x (List.mem_cons_of_mem _ s)) b k.2
              (fun x s => l x (List.mem_cons_of_mem _ s)),rfl⟩
          · right
            have hmem' : ∀ x ∈ c :: f,x ∈ u:=by
              intro x s
              simp only [List.mem_cons] at s
              rcases s with rfl | s
              · exact e
              · have p:=j x (List.mem_cons_of_mem _ s)
                simp only [List.mem_cons] at p
                rcases p with rfl | A
                · have F:=i.1 c e; have E:=k.1 x s
                  have C : x=c:=by omega
                  subst C; exact e
                · exact A
            exact z i.2 hmem'
def Ϫ (b : γ) : γ := Ť (((ß b).filter (fun p => p.2 == 3)).map Â)
def ϫ (b : γ) : γ := Ť (((ß b).filter (fun p => p.2 == 4)).map Â)
lemma Ϭ {V : Type*} [ζ V] (G : η V) [ε G.Adj]
    (F : (Ð G) 3) (B : θ V) (q : Ù G B 6) (r : V) (T : r ∈ B)
    (k : (B \ insert r (B.filter (G.Adj r))).card = 11) :
    let N := B.filter (G.Adj r); let d := B \ insert r N
    (∃ e : δ V, e.Nodup ∧ e.toFinset = d ∧ Û G e ∈ ç Ŀ 5 11 4) ∧
    (∀ c : δ V, c.Nodup → c.toFinset = d → ∀ u ∈ N, é G c u + 1 = Ö G B u) ∧
    (∀ a b : δ V, a.Nodup → b.Nodup → a.toFinset = N → b.toFinset = d →
      (r :: a ++ b).Nodup ∧ (r :: a ++ b).toFinset = B ∧
      (∀ u ∈ a, G.Adj r u) ∧ (∀ z ∈ b, ¬ G.Adj r z) ∧ Gᶜ.IsClique (a.toFinset : Set V) ∧
      2 * ė (Û G b) + 2 * (∑ u ∈ N, Ö G B u) = ∑ z ∈ B, Ö G B z) := by
  intro N d
  obtain ⟨_, x, _, v, L⟩ := ą G F B 5 q r T
  have p : ∀ c : δ V, c.Nodup → c.toFinset = d → ∀ u ∈ N, é G c u + 1 = Ö G B u :=
    fun c C n u I => by rw [ó G C, n]; exact (v u I).2
  refine ⟨?_, p, fun a b t E M P => ?_⟩
  · obtain ⟨e, D, l, h⟩ := ć G F Ŀ (ŀ G) 5 d 4 x
      (by rintro ⟨z, R⟩; have := x (d.filter (G.Adj z)) (Í ..) (û G F d z); exact ⟨z, R, by dsimp only [Ö]; omega⟩)
    rw [k] at h; exact ⟨e, D, l, h⟩
  · obtain ⟨f, g, Q, o, K⟩ := L a b t E M P
    refine ⟨f, g, Q, o, K, ?_⟩
    let w := è G b a
    have A := ā G r a b Q o F
    have i := ł G f g; rw [A] at i
    have O := Ĝ w (Û G b)
    have J : w.length = N.card := by simp [w, è, ← Ω t, M]
    have j : (w.map (Ü (Û G b).length)).sum + N.card = ∑ u ∈ N, Ö G B u := by
      have y : w.map (Ü (Û G b).length) = a.map (fun u => é G b u) := by
        simp only [w, è, List.map_map]
        exact Ì fun u _ => by simp only [Function.comp_def, ë, ð]; rfl
      rw [y, ← List.sum_toFinset _ t, M]
      have m := É (s₁ := N) (s₂ := N) rfl fun u S => p b E P u S
      rw [Å] at m; simpa using m
    dsimp only [w] at O J j; omega
def ϭ : γ:=3::128::146::Ğ
def Ϯ : γ:=3::64::140::Ğ
def ϯ : γ:=3::192::144::Ğ
def ϰ : γ:=3::192::130::Ğ
def ϱ : γ:=3::132::129::Ğ
def ϲ : γ:=3::68::136::Ğ
def ϳ : δ (γ):=[ϭ,Ϯ,ϯ,ϰ,ϱ,ϲ]
def ϴ : δ (γ × γ) := [ģ 128 146 [],ģ 128 145 Ĭ,ģ 64 140 [],ģ 192 144 [],ģ 192 136 (ĝ 20 0x2346789123780126715),ģ 192 132 (ĝ 18 0x234678912378012671),ģ 192 130 [],ģ 192 129 Ĭ,ģ 32 76 (ĝ 2 0x79),ģ 16 50 ĭ,ģ 144 144 (ĝ 17 0x2346891237801265),ģ 8 49 Ī,ģ 136 144 (ĝ 15 0x234689123780126),ģ 24 48 (ĝ 33 0x456789345678456734562451340231201),ģ 4 137 Ī,ģ 4 73 Ļ,ģ 132 144 Į,ģ 132 129 [],ģ 68 136 [],ģ 196 128 Į,ģ 36 72 (ĝ 2 0x79),ģ 12 129 Ī,ģ 12 65 Ļ,ģ 12 33 (ĝ 30 0x12345678901234567801234567146),ģ 12 17 (ĝ 28 0x1234567890123456780123457146),ģ 12 9 Ī,ģ 2 134 ĭ,ģ 2 70 ļ,ģ 130 144 (ĝ 5 0x13579),ģ 130 130 Ĭ,ģ 66 132 Ĭ,ģ 194 128 (ĝ 5 0x13579),ģ 34 68 (ĝ 4 0x3579),ģ 18 130 ĭ,ģ 18 66 ļ,ģ 18 34 (ĝ 32 0x1234567890123456780123456714635),ģ 18 18 (ĝ 30 0x123456789012345678012345714635),Ĥ 128 144 (ĝ 15 0x23456783765432),Ĥ 64 136 (ĝ 14 0x2345685765432),Ĥ 192 128 (ĝ 20 0x23467891236780126716),Ĥ 8 9 (ĝ 31 0x345678934567834567345634523423),Ĥ 4 17 (ĝ 28 0x345678945678345674563453423),Ĥ 2 6 (ĝ 27 0x12345678912345678012345674)]
def ϵ : γ:=3::128::144::Ğ
def Ϸ : δ (γ × γ) := [ģ 128 144 [],ģ 192 128 Į,ģ 4 9 Ī,ģ 2 6 ĭ]
set_option maxRecDepth 30000 in set_option maxHeartbeats 50000000 in
theorem ϸ : ((ç Ŀ 5 11 4).all (fun b =>
    Nat.ble 15 (ė b) &&
    (decide (ė b ≠ 16) || ϴ.any (fun p => p.1 == b)) &&
    (decide (ė b ≠ 15) || Ϸ.any (fun p => p.1 == b))) &&
    ϴ.all (fun p => decide (Đ p.2 p.1 ∈ ϳ)) &&
    Ϸ.all (fun p => decide (Đ p.2 p.1 = ϵ)) &&
    (ç Ŀ 4 9 3).isEmpty &&
    (ç Ŀ 5 14 4).isEmpty &&
    Œ.all (fun g => Nat.ble 20 (ė g))) = true := by decide +kernel
lemma Ϲ :
    ((ç Ŀ 5 11 4).all (fun b =>
      Nat.ble 15 (ė b) &&
      (decide (ė b ≠ 16) || ϴ.any (fun p => p.1 == b)) &&
      (decide (ė b ≠ 15) || Ϸ.any (fun p => p.1 == b))) = true) ∧
    ϴ.all (fun p => decide (Đ p.2 p.1 ∈ ϳ)) = true ∧
    Ϸ.all (fun p => decide (Đ p.2 p.1 = ϵ)) = true ∧
    (ç Ŀ 4 9 3).isEmpty = true ∧
    (ç Ŀ 5 14 4).isEmpty = true ∧
    Œ.all (fun g => Nat.ble 20 (ė g)) = true := by
  have h := ϸ; simp only [Bool.and_eq_true] at h; exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
lemma Ϻ {n k : ℕ} (G : η (Fin n)) (a : (Ð Gᶜ) k) : Ù G univ k :=
  fun S _ b => by by_contra! h; exact (a.mono h) S ⟨b, rfl⟩
lemma ϻ {n k : ℕ} (b : (ç Ŀ k n (k - 1)).isEmpty = true) :
    ∀ G : η (Fin n), ¬ ((Ð G) 3 ∧ (Ð Gᶜ) k) := fun G ⟨ht, hc⟩ => by
  classical
  have c := Ϻ G hc
  obtain ⟨_, _, _, a⟩ := ć G ht Ŀ (ŀ G) k univ (k - 1) c
    (by rintro ⟨x, d⟩; have := c (univ.filter (G.Adj x)) (Í ..) (û G ht univ x); exact ⟨x, d, by dsimp only [Ö]; omega⟩)
  simp only [card_univ, Fintype.card_fin] at a
  exact List.not_mem_nil ((List.isEmpty_iff.mp b) ▸ a)
lemma ἀ {V : Type*} [ζ V] (G : η V) [ε G.Adj]
    (e : (Ð G) 3) (S : θ V) (h : Ù G S 5) : S.card ≤ 13 := by
  by_contra! d
  obtain ⟨T, c, b⟩ := exists_subset_card_eq d
  have f : Ù G T 5 := fun I i => h I (i.trans c)
  obtain ⟨_, _, _, a⟩ := ć G e Ŀ (ŀ G) 5 T 4 f
    (by rintro ⟨x, g⟩; have := f (T.filter (G.Adj x)) (Í ..) (û G e T x); exact ⟨x, g, by dsimp only [Ö]; omega⟩)
  rw [b] at a
  exact List.not_mem_nil ((List.isEmpty_iff.mp Ϲ.2.2.2.2.1) ▸ a)
lemma ἁ : ∀ G : η (Fin 9), ¬ ((Ð G) 3 ∧ (Ð Gᶜ) 4) := ϻ Ϲ.2.2.2.1
lemma ἂ : ∀ G : η (Fin 14), ¬ ((Ð G) 3 ∧ (Ð Gᶜ) 5) := ϻ Ϲ.2.2.2.2.1
lemma ἃ {V : Type*} [ζ V] (G : η V) [ε G.Adj]
    {c : θ V} (m : c.card = 11) {a : δ V} (k : a.Nodup) (n : a.toFinset = c)
    (h : Û G a ∈ ç Ŀ 5 11 4) (o : ė (Û G a) = 16) :
    ∃ b : δ V, b.Nodup ∧ b.toFinset = c ∧ b.length = 11 ∧ Û G b ∈ ϳ := by
  have f := (σ (σ (χ Ϲ.1 _ h)).1).2
  simp only [Bool.or_eq_true, decide_eq_true_eq, o, ne_eq, not_true_eq_false, false_or] at f
  obtain ⟨p, e, g⟩ := ψ f
  obtain ⟨b, d, i⟩ := Ĕ G p.2 a
  have l := d.nodup_iff.mpr k; have j := Ø d n
  exact ⟨b, l, j, by rw [← Ω l, j, m],
    by rw [i, ← Ç g]; exact Æ (χ Ϲ.2.1 p e)⟩
lemma ἄ {V : Type*} [ζ V] (G : η V) [ε G.Adj]
    {c : θ V} (m : c.card = 11) {a : δ V} (k : a.Nodup) (n : a.toFinset = c)
    (h : Û G a ∈ ç Ŀ 5 11 4) (o : ė (Û G a) = 15) :
    ∃ b : δ V, b.Nodup ∧ b.toFinset = c ∧ b.length = 11 ∧ Û G b = ϵ := by
  have f := (σ (χ Ϲ.1 _ h)).2
  simp only [Bool.or_eq_true, decide_eq_true_eq, o, ne_eq, not_true_eq_false, false_or] at f
  obtain ⟨p, e, g⟩ := ψ f
  obtain ⟨b, d, i⟩ := Ĕ G p.2 a
  have l := d.nodup_iff.mpr k; have j := Ø d n
  exact ⟨b, l, j, by rw [← Ω l, j, m],
    by rw [i, ← Ç g]; exact Æ (χ Ϲ.2.2.1 p e)⟩
def ἅ : δ (γ × ℕ × ℕ × ℕ × ℕ) := [([1, 14], 4, 0x551410a05404800005225009048104400004424a, 4, 24), ([6, 1025], 4, 0x160518191024000084611805144158550041, 4, 24), ([12, 17], 4, 0x5680009000045412001160146500154104258101, 4, 24)]
def ἆ : δ (γ) := [ĝ 2 0x35, ĝ 14 0x2345678765432, ĝ 15 0x234689123780126]
def ἇ : δ (γ × ℕ × ℕ × ℕ × ℕ) := [Ŷ 6 9 49 0x1bc4e40260b415b9b22e7 3 20, Ŷ 6 9 561 0x9458021a018a014171 2 12, Ŷ 6 9 1073 0x454840284c1420d215 2 12, ŷ 6 33 393 0x5402415001104105410414524041042101504596 4 24, ŷ 6 49 73 0x45114101800010584010005014a4a8522148 4 24, Ŷ 6 49 137 0x1068a010c48212c0e14 2 12, Ŷ 6 49 265 0x60a8042520014505ea 2 12, Ŷ 6 49 521 0xa3108023008a3603c4 2 12, ŷ 6 49 1033 0x5a161118000a416c0324001032f3204eb015 6 36, ŷ 6 97 385 0x1816040080014000209045104401900065545528 4 24, ŷ 6 257 1121 0x24054400814044120410211004018001144551aa 4 24, ŷ 6 265 1057 0x1805445401004411104846111041005694195 4 24, ŷ 9 14 49 0x1a440014400004469100040044511492906a 4 24, Ŷ 9 14 50 0x240e100180aca0592a 2 12, ŷ 9 14 52 0x100404400001400514100140000001054055 2 12, Ŷ 9 14 560 0x140205c64808060e59 2 12, Ŷ 9 14 1072 0x1202104a1a88225156 2 12, ŷ 12 52 1153 0x401450042145414106140015040400430155965 4 24, ŷ 257 262 1120 0x44020140414148110860000021111001019851a9 4 24]
def Ἀ : δ (γ × ℕ × ℕ × ℕ × ℕ) := [Ŷ 6 9 49 0xd008c428044511a8c2 2 12, ŷ 6 17 73 0x4110101400400050000010400451011001414 2 12, Ŷ 9 14 48 0x250094428407820d01a 2 12, Ŷ 10 48 521 0x480a1840982d0c0d5 2 12, Ŷ 10 50 513 0x48454c4492041460d 2 12, Ŷ 18 72 529 0x11400661021e01c44c1 2 12, Ŷ 18 74 513 0x808650c4480231458a 2 12]
def Ἁ : δ (γ) := [ĝ 2 0x35, ĝ 12 0x23456765432, ĝ 15 0x234789123680127]
def Ἂ : δ (γ × ℕ × ℕ × ℕ × ℕ) := [ŷ 6 9 49 0x504064400091511000510005452500912114126 4 24, ŷ 6 513 1153 0x401106441044840090044409024104204442814a 4 24, ŷ 513 518 1152 0x400408441108880094510041510500649044014a 4 24]
def Ἃ : δ (γ) := [ĝ 2 0x35, ĝ 3 0x179]
def Ἄ : δ (γ × ℕ × ℕ × ℕ × ℕ) := [ŷ 6 9 49 0x8160524401006000005001550548a051622 4 24, ŷ 9 14 48 0x180000608521420581411900001550514222 4 24, Ŷ 10 48 521 0xa400c508205804ca3a 2 12, Ŷ 10 50 513 0x9402582521201142c3 2 12]
def Ἅ : δ (γ) := [ĝ 21 0x123467891236780126716]
def Ἆ : δ (γ × ℕ × ℕ × ℕ × ℕ) := [Ŷ 6 9 49 0x450246414281121c1c 2 12, Ŷ 6 17 73 0x4166228301c08e1802 2 12]
def Ἇ : δ (γ) := [ĝ 15 0x234789123680127, ĝ 25 0x1456789345678456734564534]
def ἐ : δ (γ × ℕ × ℕ × ℕ × ℕ) := [ŷ 6 9 49 0x504454802115441000404400994051564126 4 24]
def ἑ : δ (γ × δ (γ) × ℕ × δ (γ × ℕ × ℕ × ℕ × ℕ)) :=
  [(ϭ, [], 0, Ἀ), (Ϯ, Ἁ, 3, Ἂ),
   (ϯ, Ἃ, 2, Ἄ), (ϰ, Ἅ, 1, Ἆ),
   (ϱ, [], 0, []), (ϲ, Ἇ, 3, ἐ)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 100000000 in
theorem ἒ :
    (Ž.all (fun g => Đ g.reverse ņ == ņ) &&
     (ἅ.map Â).all š &&
     Ų 26 ņ (Ū 4 12 Ž (ἅ.map Â)) &&
     [Ň, ň, ŉ, Ŋ, ŋ, Ō, ō, Ŏ, ŏ, Ő, ő].all (fun b => Ų 26 b [])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 100000000 in
theorem ἓ : ź 26 (ϵ, ἆ, 3, ἇ) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 100000000 in
theorem ἔ : ἑ.all (ź 26) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 100000000 in
theorem ἕ : (ἅ.all (Ź 25 4 39 ņ) && ἇ.all (Ź 25 4 39 ϵ)) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 100000000 in
theorem Ἐ : ἑ.all (fun s => s.2.2.2.all (Ź 25 4 39 s.1)) = true := by decide +kernel
lemma Ἑ {V : Type*} [ζ V] (G : η V) [ε G.Adj]
    (L : (Ð G) 3) (B : θ V) (ὴ : B.card = 15)
    (Ὑ : (∑ x ∈ B, Ö G B x) ≤ 52) (l : Ù G B 6) :
    ∃ (Ὓ : δ V) (ᾒ v ᾑ ᾊ : ℕ), Ὓ.Nodup ∧ Ὓ.toFinset = B ∧ 25 ≤ ė (Û G Ὓ) ∧
      ş (Û G Ὓ) ᾒ v ᾑ 4 (39 - ė (Û G Ὓ)) ᾊ = true := by
  by_cases C : ∃ x ∈ B, Ö G B x ≤ 2
  · obtain ⟨r, e, c, d, m, f, U, j, ὑ, ᾎ, i, Q, o, ὧ⟩ :=
      ń G L B (card_pos.mp (by omega)) 2 l (fun _ => C)
    have ὲ := (List.nodup_append.mp (Ξ m).2).2.1
    have ᾄ : c.length = 14 - d := by
      have X := congrArg Finset.card f
      simp only [Ω m, List.length_append, À] at X; omega
    have ᾉ : c.length ≤ 13 := by rw [← Ω ὲ]; exact ἀ G L _ (Ń G r e c l m f j)
    have k : ė (ã (è G c e) (Û G c)) ≤ 26 := by
      have := ł G m f; rw [ὧ] at this; omega
    rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
    · have ὔ : Û G c = Ņ := Æ (χ œ _ (by simpa [ὴ] using Q))
      rw [Ĝ, ὔ] at k; have : (è G c e).length = 1 := by simp [è, ὑ]
      have : ė Ņ = 26 := rfl; omega
    · have ὤ : Û G c ∈ Œ := Æ (χ Ŕ _ (by simpa [ὴ] using Q))
      have Ὤ := σ ἒ; have Ὣ := σ Ὤ.1; have Ὢ := σ Ὣ.1
      rcases Λ ὤ with ὔ | Ὄ
      · exact ϖ G L r e c m f U j ņ Ž ἅ 4 25 4 39 ὔ Ὢ.1 Ὢ.2
          (Ŵ 26 ņ _ Ὣ.2 _ (ὔ ▸ o) i (ὔ ▸ k)) (σ ἕ).1
      · exact absurd (Ŵ 26 _ [] (χ Ὤ.2 _ Ὄ) _ o i k) (by simp)
  · push Not at C
    have q : ∀ x ∈ B, 3 ≤ Ö G B x := fun x S => by have := C x S; omega
    let Ġ := B.filter fun x => Ö G B x = 3; let T := B \ Ġ
    have Ὧ : Ġ.Nonempty := by
      by_contra O; rw [not_nonempty_iff_eq_empty] at O
      have : 60 ≤ ∑ x ∈ B, Ö G B x := calc 60 = ∑ _ ∈ B, 4 := by simp [ὴ]
        _ ≤ _ := sum_le_sum fun x S => by
          have := q x S; have ᾇ : Ö G B x ≠ 3 := fun ᾅ => by have : x ∈ Ġ := ν ⟨S, ᾅ⟩; simp [O] at this
          omega
      omega
    have ᾃ : T.Nonempty := by
      by_contra O; rw [not_nonempty_iff_eq_empty] at O
      have ᾐ : ∑ x ∈ B, Ö G B x = 45 :=
        (É (g := fun _ => 3) rfl fun x S => (by by_contra ὺ; have : x ∈ T := mem_sdiff.mpr ⟨S, by simp [Ġ, ὺ]⟩; simp [O] at this)).trans (by simp [ὴ])
      have := ł G (B := B) (nodup_toList B) (by ext z; simp); omega
    obtain ⟨r, p, y, w, ὸ⟩ : ∃ r ∈ Ġ, ∃ y ∈ T, G.Adj r y := by
      by_contra M; push Not at M
      obtain ⟨r, p⟩ := Ὧ; obtain ⟨y, w⟩ := ᾃ
      have ὗ : B.filter (G.Adj r) ⊆ Ġ := fun u Y => by
        by_contra ᾌ; exact M r p u (mem_sdiff.mpr ⟨(μ Y).1, ᾌ⟩) (μ Y).2
      have ὖ : B.filter (G.Adj y) ⊆ T := fun u Y => mem_sdiff.mpr ⟨(μ Y).1, fun ᾅ => M u ᾅ y w (μ Y).2.symm⟩
      have ᾁ : Disjoint (B.filter (G.Adj r)) (B.filter (G.Adj y)) := disjoint_left.mpr fun z X έ => (ξ (ὖ έ)).2 (ὗ X)
      have ᾂ : Gᶜ.IsClique ((B.filter (G.Adj r) ∪ B.filter (G.Adj y) : θ V) : Set V) := fun a U b ὔ ὕ => by
        refine ⟨ὕ, fun F => ?_⟩
        rcases mem_union.mp (mem_coe.mp U) with ha1 | ha2 <;> rcases mem_union.mp (mem_coe.mp ὔ) with Ὦ | Ὥ
        · exact (û G L B r ha1 Ὦ ὕ).2 F
        · exact M a (ὗ ha1) b (ὖ Ὥ) F
        · exact M b (ὗ Ὦ) a (ὖ ha2) F.symm
        · exact (û G L B y ha2 Ὥ ὕ).2 F
      have Ὗ := l _ (union_subset (Í ..) (Í ..)) ᾂ
      rw [card_union_of_disjoint ᾁ] at Ὗ
      have ὣ := (μ p).2
      have ὶ : 4 ≤ Ö G B y := by have K := (ξ w).1; have := q y K; have h := (ξ w).2; simp only [Ġ, mem_filter, K, true_and] at h; omega
      change Ö G B r + Ö G B y < 6 at Ὗ; omega
    have ὢ := (μ p).1; have ὣ := (μ p).2
    let N := B.filter (G.Adj r); let J := B \ insert r N
    have ὰ : N.card = 3 := ὣ
    have Ὕ : y ∈ N := ν ⟨(ξ w).1, ὸ⟩
    have ὶ : 4 ≤ Ö G B y := by have K := (ξ w).1; have := q y K; have h := (ξ w).2; simp only [Ġ, mem_filter, K, true_and] at h; omega
    have ά : 10 ≤ ∑ u ∈ N, Ö G B u := by
      have ᾋ := add_sum_erase N (Ö G B) Ὕ
      have ᾓ : 6 ≤ ∑ u ∈ N.erase y, Ö G B u := calc 6 = ∑ _ ∈ N.erase y, 3 := by rw [sum_const, Ë Ὕ, ὰ]; simp
        _ ≤ _ := sum_le_sum fun u Y => q u (Í _ _ (mem_of_mem_erase Y))
      omega
    have Ὅ : J.card = 11 := by
      have ᾈ := Ä (insert_subset ὢ (Í (G.Adj r) B))
      rw [Ã (by simp)] at ᾈ; change J.card + (N.card + 1) = B.card at ᾈ; omega
    obtain ⟨⟨n, P, ὓ, A⟩, hcnt, hfb⟩ := Ϭ G L B l r ὢ Ὅ
    obtain ⟨W, ὥ, ᾀ, _⟩ := Ă G N n
    obtain ⟨_, _, _, _, _, ᾍ⟩ := hfb W n ὥ P ᾀ ὓ
    have ὼ : 15 ≤ ė (Û G n) := È
      (σ (σ (χ Ϲ.1 _ A)).1).1
    have ύ : ė (Û G n) ≤ 16 := by dsimp only [N] at ά; omega
    have D : ∀ (c : δ V), c.Nodup → c.toFinset = J →
        ∃ e : δ V, (r :: e ++ c).Nodup ∧ (r :: e ++ c).toFinset = B ∧
          (∀ x ∈ e, G.Adj r x) ∧ (∀ x ∈ c, ¬ G.Adj r x) ∧ (è G c e).Pairwise (· ≤ ·) ∧
          Ł 6 3 (Û G c) (è G c e) ∧ ė (ã (è G c e) (Û G c)) ≤ 26 := fun c t I => by
      obtain ⟨e, ὦ, ὐ, i⟩ := Ă G N c
      obtain ⟨m, f, U, j, ώ, _⟩ := hfb e c ὦ t ὐ I
      have ὑ : e.length = 3 := by rw [← Ω ὦ, ὐ, ὰ]
      have ᾏ : ∀ s ∈ è G c e, s ∈ á 6 3 (Û G c) := fun s ί => by
        obtain ⟨x, S, rfl⟩ := Δ ί; have ᾆ : x ∈ N := ὐ ▸ ω S
        have := q x (Í _ _ ᾆ); have := l (B.filter (G.Adj x)) (Í ..) (û G L B x)
        have X := hcnt c t I x ᾆ; rw [ó G t] at X
        have ή := ù G c t (c.toFinset.filter (G.Adj x)) (Í ..) (û G L _ x)
        change Ú (c.map fun z => decide (G.Adj x z)) ∈ _; rw [ø]
        exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨ή, by simp; dsimp only [Ö] at *; omega⟩, rfl⟩
      have ό := ü G B 6 l e c (Ξ m).2
        (fun x S => f ▸ ω (.tail _ (Γ S))) ώ
      have k : ė (ã (è G c e) (Û G c)) ≤ 26 := by
        have := ł G m f; rw [ā G r e c U j L] at this; omega
      exact ⟨e, m, f, U, j, i, ⟨by simp [è, ὑ], ᾏ, ό⟩, k⟩
    rcases (show ė (Û G n) = 15 ∨ ė (Û G n) = 16 by omega) with Ὡ | Ὠ
    · obtain ⟨c, t, I, _, R⟩ := ἄ G Ὅ P ὓ A Ὡ
      obtain ⟨e, m, f, U, j, i, o, k⟩ := D c t I
      have X := σ ἓ; have έ := σ X.1
      exact ϖ G L r e c m f U j ϵ ἆ ἇ 3 25 4 39 R έ.1 έ.2
        (ŵ 26 ϵ _ X.2 _ (R ▸ o) i (R ▸ k)) (σ ἕ).2
    · obtain ⟨c, t, I, _, ὒ⟩ := ἃ G Ὅ P ὓ A Ὠ
      obtain ⟨e, m, f, U, j, i, o, k⟩ := D c t I
      obtain ⟨s, E, Ὃ⟩ := Δ (show Û G c ∈ ἑ.map Â from ὒ)
      have Z : s.1 = Û G c := Ὃ
      have ὡ := σ (χ ἔ s E)
      have ὠ := σ ὡ.1
      exact ϖ G L r e c m f U j s.1 s.2.1 s.2.2.2 s.2.2.1 25 4 39 Z.symm ὠ.1 ὠ.2
        (ŵ 26 s.1 _ ὡ.2 _ (by rw [Z]; exact o) i (by rw [Z]; exact k)) (χ Ἐ s E)
lemma Ἒ {V : Type*} [ζ V] (G : η V) [ε G.Adj] (e : (Ð G) 3)
    {a : δ V} (c : a.Nodup) (u : V) {k : ℕ} (d : Ö G a.toFinset u = k) :
    Ú (a.map fun z => decide (G.Adj u z)) ∈ ((ß (Û G a)).filter (fun p => p.2 == k)).map Â := by
  have b := ù G a c (a.toFinset.filter (G.Adj u)) (Í ..) (û G e _ u)
  rw [ø G a u]; simp only [Ö] at d
  exact List.mem_map.mpr ⟨(_, k), List.mem_filter.mpr ⟨by rw [← d]; exact b, by simp⟩, rfl⟩
lemma Ἓ {V : Type*} (G : η V) [ε G.Adj]
    (a f : δ V) (b : γ) (d : b.Pairwise (· ≤ ·))
    (e : (è G a f).Pairwise (· ≤ ·))
    (g : ∀ c ∈ è G a f, c ∈ b) :
    è G a f ∈ Ϩ f.length b (Þ (Û G a)) (ϝ (è G a f) (Þ (Û G a))) :=
  ϩ f.length b (Þ (Û G a)) (è G a f) (by simp [è]) g d e
    fun c h => by obtain ⟨u, _, rfl⟩ := Δ h; rw [ĕ, ë]; have := ŕ (a.map fun y => decide (G.Adj u y)); simpa [List.length_map] using this
lemma Ἔ {V : Type*} [ζ V] (G : η V) [ε G.Adj]
    {B : θ V} (r : V) (a b : δ V)
    (e : (r :: a ++ b).Nodup) (d : (r :: a ++ b).toFinset = B)
    (i : ∀ x ∈ a, G.Adj r x) (c : ∀ x ∈ b, ¬ G.Adj r x) (h : (Ð G) 3) :
    ϝ (è G b a) (Þ (Û G b)) = b.map (Ö G B) := by
  have g := Ϡ (è G b a) (Û G b)
  rw [← ā G r a b i c h, show (è G b a).length + 1 = a.length + 1 by simp [è], ò] at g
  have f : ((r :: a ++ b).map (é G (r :: a ++ b))).drop (a.length + 1) =
      b.map (é G (r :: a ++ b)) := by
    rw [List.map_append, List.drop_append_of_le_length (by simp)]; simp
  rw [← g]; change ((r :: a ++ b).map (é G (r :: a ++ b))).drop (a.length + 1) = _; rw [f]
  exact Ì fun z _ => by rw [ó G e, d]
lemma Ἕ {n : ℕ} (G : η (Fin n)) [ε G.Adj]
    (e : (Ð Gᶜ) 7) (v : Fin n) : Ù G ((Î Gᶜ) v) 6 := fun S c f => by
  have a : v ∉ S := fun h => (((Ñ Gᶜ) v v).mp (c h)).1 rfl
  have b : Gᶜ.IsClique (insert v S : θ (Fin n)) := by
    rw [coe_insert, isClique_insert_of_notMem a]; exact ⟨f, fun x d => ((Ñ Gᶜ) v x).mp (c d)⟩
  by_contra! h; exact (e.mono (by rw [Ã a]; omega)) (insert v S) ⟨b, rfl⟩
def ἠ : δ (γ × δ (γ)) :=
  [(ϭ, [[73, 266, 529, 1058]]), (Ϯ, []), (ϯ, []), (ϰ, []), (ϱ, []),
   (ϲ, [[14, 521, 560, 1153], [49, 518, 521, 1160], [138, 521, 548, 1041]])]
def ἡ : γ := ĝ 3 0x321
def ἢ : γ := ĝ 45 0xdecdbcdeabcde9abcde89abcde4345623456123401234
def ἣ : γ := ĝ 18 0xa84345623451201234
def ἤ (a b c d : ℕ) (v : γ) : γ × γ := ([a,b,c,d], v)
def ἥ : γ:=15::584::2116::540::1074::ϵ
def ἦ : γ:=15::584::2116::2116::270::ϭ
def ἧ : γ:=15::584::1064::2116::561::ϭ
def Ἠ : γ:=15::584::1064::1058::1122::ϭ
def Ἡ : γ:=15::584::1064::2116::785::ϭ
def Ἢ : γ:=15::1104::2084::2082::550::ϲ
def Ἣ : δ (γ):=[ἥ,ἦ,ἧ,Ἠ,Ἡ,Ἢ]
def Ἤ : δ (γ × γ):=[ἤ 270 1074 73 529 (ĝ 4 0x2312),ἤ 270 1097 50 529 (ĝ 23 0xdecbcd789a6785678323123),ἤ 278 1073 74 521 (ĝ 21 0xdecbcd789678567323123),ἤ 278 1098 49 521 (ĝ 6 0xa82312),ἤ 777 1073 22 74 (ĝ 19 0xdcba98789abcd523123),ἤ 777 1098 22 49 (ĝ 24 0xdecabcd8789a678567832312),ἤ 785 1074 14 73 (ĝ 22 0xdecabcd878967856732312),ἤ 785 1097 14 50 (ĝ 21 0xdcbab989789abcd523123)]
def Ἥ : δ (γ × γ):=[ἤ 270 73 529 1058 ἡ,ἤ 1097 14 50 769 (ĝ 48 0xeca8789abcd6789abcde56789abcd4345623451234501234),ἤ 1074 73 266 529 (ĝ 55 0xdecdebcdeabcde989abcde78956434523456123456789abcd012345),ἤ 1097 50 266 529 (ĝ 53 0xecdeb789abcde6789ab56789abc45678932345678912301234567),ἤ 561 73 266 1058 ἡ,ἤ 1122 73 266 529 ἡ,ἤ 394 73 529 1058 (ĝ 55 0xdecdebcdeabcde989abcde78956434562345123456789abcd012345),ἤ 785 73 266 1058 ἡ,ἤ 1097 50 266 769 (ĝ 75 0xecdbab9abcd89abc789a6789abcde56789a456789abc323456789ab1234567890123456789a),ἤ 585 266 529 1058 (ĝ 84 0xedecdebcdeabc9abcde89abc7896789abc56789abc43456789abc23456789a123456789ab0123456789a),ἤ 1097 266 529 1058 (ĝ 54 0xecdeb9789abcde6789ab56789abc43456789234567891201234567)]
def Ἦ : δ (γ × γ):=[ἤ 561 14 521 1153 (ĝ 61 0xecdbab9abc89ab789abc678956789ab45673456789abc2312345678012345),ἤ 1161 49 518 521 (ĝ 76 0xecdbabc9abcde89abcde789abc678956789abcd45673456789ab234123456789abcde0123456),ἤ 550 138 521 1041 ἡ,ἤ 1162 49 518 521 (ĝ 20 0xa8645634562341201234),ἤ 142 521 548 1041 (ĝ 29 0xdecdbcdeabcd9abcde89abcd63212),ἤ 564 14 521 1153 (ĝ 45 0xdecdbcdeabcde9abcde89abcde6456345234123401234),ἤ 526 49 521 1160 (ĝ 56 0xecbc9abc8789abc678956789ab43456789abc2345612345678012345),ἤ 1161 14 521 560 (ĝ 82 0xecdbabc9abcde89abcd789abc6789abc56789abc456789a3456789abc2345123456789ab0123456789),ἤ 564 138 521 1041 (ĝ 21 0xecdebc789678567323123),ἤ 1169 14 521 560 (ĝ 34 0xecdeabc864567893456789231201234567),ἤ 550 49 521 1160 (ĝ 76 0xecdbcab9abcde89abcde789abc678956789abcd43456723456789ab123456789abcde0123456),ἤ 1073 138 521 548 (ĝ 38 0xdecdbcdabcde9abc89abcd7896789567323123),ἤ 585 14 560 1153 ἢ,ἤ 585 49 518 1160 ἣ,ἤ 585 138 548 1041 (ĝ 56 0xdecdbcdabcde9abcd89abcde7896789a567843456234512345601234),ἤ 142 521 560 1153 (ĝ 61 0xecdba9abc89ab789abc678956789ab43456723456789abc12345678012345),ἤ 1169 138 521 548 (ĝ 44 0xdecbcdeabc9abc89a789abcde6789abc56789abcd321),ἤ 777 14 560 1153 ἢ,ἤ 777 49 518 1160 ἣ,ἤ 777 138 548 1041 (ĝ 64 0xdecbcdeabc9abcd89ab789abcde6789abcd56789abcde4345623451234501234),ἤ 526 521 560 1153 (ĝ 69 0xecbcde9abcd89a789abc678956789abcd43456789ab23456123456789abcde0123456),ἤ 561 518 521 1160 (ĝ 75 0xebcde9abcde89a789abc6789abc56789abc43456789abc23456789123456789ab0123456789),ἤ 1073 518 521 1160 (ĝ 69 0xecdebab9abc89ab789abcde6789ab56789abc4345678923456789a123456012345678),ἤ 1162 521 548 1041 (ĝ 37 0xdecbcd9789abcd6789abcde56789abcd32123)]
def Ἧ : δ (γ × ℕ × ℕ × ℕ × ℕ) :=
  [(ἥ, 16, 0x110211120100121111111111001125101011101311311020003302002102051030203111, 10, 54),
   (ἦ, 0, 0, 11, 50), (ἧ, 0, 0, 10, 48), (Ἠ, 0, 0, 9, 46), (Ἡ, 0, 0, 10, 48), (Ἢ, 0, 0, 10, 48)]
def ἰ : δ (γ × δ (γ × γ)) :=
  [(ϭ, Ἥ), (Ϯ, []), (ϯ, []), (ϰ, []), (ϱ, []), (ϲ, Ἦ)]
set_option maxRecDepth 30000 in set_option maxHeartbeats 100000000 in
theorem ἱ :
    (ἠ.all (fun p =>
      (Ϩ 4 (Ϫ p.1) (Þ p.1) (Ψ 11 4)).all
        (fun e => !à 6 (ß p.1) e || p.2.contains e) &&
      p.2.all (fun e => ş (ã e p.1) 0 0 7 3 8 46)) &&
     Ἧ.all (fun t => ş t.1 t.2.1 t.2.2.1 t.2.2.2.1 3 7 t.2.2.2.2) &&
     ((ϫ ϵ).all (fun f =>
      (ϫ ϵ).all (fun ŷ =>
        if !Nat.ble f ŷ then true else
        match ϙ f (Ψ 11 4) with
        | none => true
        | some j =>
          match ϙ ŷ j with
          | none => true
          | some i =>
            (Ϩ 2 (Ϫ ϵ) (Þ ϵ) i).all (fun d =>
              !à 6 (ß ϵ) (f :: ŷ :: d) || Ἤ.any (fun p => p.1 == (f :: ŷ :: d))))) &&
      Ἤ.all (fun p => decide (Đ p.2 (ã p.1 ϵ) ∈ Ἣ))) &&
     ἰ.all (fun a =>
      (List.range 11).all (fun h =>
        let g := (Ψ 11 4).set h 5
        (ϫ a.1).all (fun ŷ =>
          match ϙ ŷ g with
          | none => true
          | some b =>
            (Ϩ 3 (Ϫ a.1) (Þ a.1) b).all (fun c =>
              !à 6 (ß a.1) (ŷ :: c) || a.2.any (fun p => p.1 == (ŷ :: c))))) &&
      a.2.all (fun p => decide (Đ p.2 (ã p.1 a.1) ∈ Ἣ)))) = true := by decide +kernel
lemma ἲ (b : γ) (g : b ∈ ϳ) (c : γ)
    (a : c ∈ Ϩ 4 (Ϫ b) (Þ b) (Ψ 11 4))
    (e : à 6 (ß b) c = true) :
    ş (ã c b) 0 0 7 3 8 46 = true := by
  obtain ⟨p, d, rfl⟩ := Δ (show b ∈ ἠ.map Â from g)
  obtain ⟨i, h⟩ := σ (χ (σ (σ (σ ἱ).1).1).1 p d)
  have f := χ i c a; simp only [e, τ, Bool.false_or] at f
  exact χ h c (List.contains_iff_mem.mp f)
theorem ἳ {V : Type*} [ζ V] (G : η V) [ε G.Adj]
    (O : (Ð G) 3) (B : θ V) (ὓ : B.card = 16) (k : Ù G B 6)
    (i : ∀ x ∈ B, Ö G B x = 4) :
    ∃ a : δ V, a.Nodup ∧ a.toFinset = B ∧ ş (Û G a) 0 0 7 3 8 46 = true := by
  classical
  obtain ⟨r, P⟩ := card_pos.mp (show 0 < B.card by omega)
  let N := B.filter (G.Adj r); let n := B \ insert r N
  have L : N.card = 4 := i r P
  have h : n.card = 11 := by
    have Z := Ä (insert_subset P (Í (G.Adj r) B))
    rw [Ã (by simp)] at Z; change n.card + (N.card + 1) = B.card at Z; omega
  obtain ⟨⟨j, p, J, s⟩, hcnt, hfb⟩ := Ϭ G O B k r P h
  obtain ⟨m, D, T, _⟩ := Ă G N j
  obtain ⟨_, _, _, _, _, ὑ⟩ := hfb m j D p T J
  have v : ė (Û G j) = 16 := by
    have Ὄ : (∑ z ∈ B, Ö G B z) = 64 := calc _ = ∑ _ ∈ B, 4 := É rfl i
      _ = 64 := by simp [ὓ]
    have M : (∑ u ∈ N, Ö G B u) = 16 := calc _ = ∑ _ ∈ N, 4 := É rfl fun u ὐ => i u (Í _ _ ὐ)
      _ = 16 := by simp [L]
    dsimp only [N] at M; omega
  obtain ⟨a, l, w, X, y⟩ := ἃ G h p J s v
  obtain ⟨e, E, t, q⟩ := Ă G N a
  obtain ⟨f, g, Ὃ, o, S, _⟩ := hfb e a E l t w
  have R : e.length = 4 := by rw [← Ω E, t, L]
  let Ὅ := r :: e ++ a; let b := Û G a; let Y := è G a e
  have F := ā G r e a Ὃ o O
  have K : ϝ Y (Þ b) = Ψ 11 4 := by
    rw [Ἔ G r e a f g Ὃ o O]
    refine List.eq_replicate_iff.mpr ⟨by simp [X], fun d U => ?_⟩
    obtain ⟨x, C, rfl⟩ := Δ U; exact i x (sdiff_subset (w ▸ ω C))
  have I : Y ∈ Ϩ 4 (Ϫ b) (Þ b) (Ψ 11 4) := by
    rw [← K, ← R]; refine Ἓ G a e (Ϫ b) (Ũ _) q fun c ὒ => ?_
    obtain ⟨x, C, rfl⟩ := Δ ὒ; have A : x ∈ N := t ▸ ω C
    exact (Ŧ _).mem_iff.mpr (Ἒ G O l x (by
      have W := hcnt a l w x A; have ὔ := i x (Í _ _ A); rw [ó G l] at W; dsimp only [Ö] at *; omega))
  have Q := ü G B 6 k e a (Ξ f).2
    (fun x C => g ▸ ω (.tail _ (Γ C))) S
  exact ⟨Ὅ, f, g, by rw [F]; exact ἲ b y Y I Q⟩
lemma ἴ (g : γ) (b : g ∈ Ἣ) : ∃ bs v ew lo, ş g bs v ew 3 7 lo = true := by
  obtain ⟨t, a, rfl⟩ := Δ (show g ∈ Ἧ.map Â from b)
  exact ⟨t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2, χ (σ (σ (σ ἱ).1).1).2 t a⟩
lemma ἵ (b : γ) (o : b ∈ ϳ) (h : ℕ) (i : h < 11)
    (ŷ : ℕ) (k : ŷ ∈ ϫ b) (d : γ)
    (f : ϙ ŷ ((Ψ 11 4).set h 5) = some d)
    (c : γ) (g : c ∈ Ϩ 3 (Ϫ b) (Þ b) d)
    (j : à 6 (ß b) (ŷ :: c) = true) :
    ∃ mv : γ, Đ mv (ã (ŷ :: c) b) ∈ Ἣ := by
  obtain ⟨s, l, rfl⟩ := Δ (show b ∈ ἰ.map Â from o)
  obtain ⟨r, q⟩ := σ (χ (σ ἱ).2 s l)
  have m := χ (χ r h (List.mem_range.mpr i)) ŷ k; rw [f] at m
  have n := χ m c g; simp only [j, τ, Bool.false_or] at n
  obtain ⟨p, a, e⟩ := ψ n
  exact ⟨p.2, (Ç e) ▸ Æ (χ q p a)⟩
theorem ἶ {V : Type*} [ζ V] (G : η V) [ε G.Adj]
    (ὢ : (Ð G) 3) (B : θ V) (ᾼ : B.card = 16) (D : Ù G B 6)
    (ὰ : ∀ x ∈ B, 4 ≤ Ö G B x) (Ὰ : (∑ x ∈ B, Ö G B x) = 66) :
    ∃ (f : δ V) (ᾛ v ᾚ ᾊ : ℕ),
      f.Nodup ∧ f.toFinset = B ∧ ş (Û G f) ᾛ v ᾚ 3 7 ᾊ = true := by
  classical
  have Ὧ : ∀ z ∈ B, Ö G B z ≤ 5 := fun z _ => by
    have := D (B.filter (G.Adj z)) (Í ..) (û G ὢ B z); dsimp only [Ö]; omega
  let ᾜ := B.filter fun z => Ö G B z = 5
  have ᾘ : ᾜ.card = 2 := by
    have ὧ := É (s₁ := B) (s₂ := B) rfl fun z ὒ =>
      (show Ö G B z = 4 + if Ö G B z = 5 then 1 else 0 by have := ὰ z ὒ; have := Ὧ z ὒ; split_ifs <;> omega)
    simp only [Å, ← card_filter, sum_const, Ê, ᾼ] at ὧ
    change (∑ x ∈ B, Ö G B x) = 16 * 4 + ᾜ.card at ὧ; omega
  obtain ⟨x, y, ὥ, U⟩ := card_eq_two.mp ᾘ
  have Ὤ : x ∈ ᾜ := by rw [U]; simp
  have Ὣ : y ∈ ᾜ := by rw [U]; simp
  have ᾠ := (μ Ὤ).1; have ᾍ := (μ Ὣ).1
  have ὕ := (μ Ὤ).2; have έ := (μ Ὣ).2
  have j : ∀ z ∈ B, z ≠ x → z ≠ y → Ö G B z = 4 := fun z ὒ Ὅ Ὄ => by
    have := ὰ z ὒ; have := Ὧ z ὒ; by_contra ᾭ
    have ᾋ : z ∈ ᾜ := ν ⟨ὒ, by omega⟩; rw [U] at ᾋ; simp [Ὅ, Ὄ] at ᾋ
  obtain ⟨r, R⟩ := card_pos.mp (show 0 < ((B.filter (G.Adj x)).erase y).card by
    by_cases ᾌ : y ∈ B.filter (G.Adj x)
    · rw [Ë ᾌ]; dsimp only [Ö] at ὕ; omega
    · rw [erase_eq_of_notMem ᾌ]; dsimp only [Ö] at ὕ; omega)
  have Z := (ρ R).1; have ί := (μ (ρ R).2).1
  have ᾎ := (μ (ρ R).2).2
  have ᾢ := j r ί ᾎ.ne.symm Z
  let N := B.filter (G.Adj r); let K := B \ insert r N
  have ὦ : N.card = 4 := ᾢ; have E : x ∈ N := ν ⟨ᾠ, ᾎ.symm⟩
  have q : K.card = 11 := by
    have ᾮ := Ä (insert_subset ί (Í (G.Adj r) B))
    rw [Ã (by simp)] at ᾮ; change K.card + (N.card + 1) = B.card at ᾮ; omega
  obtain ⟨⟨J, ὠ, ᾄ, ὗ⟩, hcnt, hfb⟩ := Ϭ G ὢ B D r ί q
  obtain ⟨Ὠ, ᾒ, ᾨ, _⟩ := Ă G N J
  obtain ⟨_, _, _, _, _, ᾷ⟩ := hfb Ὠ J ᾒ ὠ ᾨ ᾄ
  have X : ∀ (ὓ : δ V) (ᾉ : γ), ὓ.Nodup → ὓ.toFinset = B → Đ ᾉ (Û G ὓ) ∈ Ἣ →
      ∃ (f : δ V) (ᾛ v ᾚ ᾊ : ℕ), f.Nodup ∧ f.toFinset = B ∧ ş (Û G f) ᾛ v ᾚ 3 7 ᾊ = true :=
    fun ὓ ᾉ ᾥ ᾫ ᾶ => by
      obtain ⟨ᾈ, ᾬ, Ᾰ⟩ := Ĕ G ᾉ ὓ
      obtain ⟨ᾛ, v, ᾚ, ᾊ, ᾔ⟩ := ἴ (Û G ᾈ) (by rwa [Ᾰ])
      exact ⟨ᾈ, ᾛ, v, ᾚ, ᾊ, ᾬ.nodup_iff.mpr ᾥ, Ø ᾬ ᾫ, ᾔ⟩
  by_cases ᾏ : G.Adj r y
  · have ὤ : y ∈ N := ν ⟨ᾍ, ᾏ⟩
    have ᾖ : (∑ u ∈ N, Ö G B u) = 18 := by
      have ὧ := É (s₁ := N) (s₂ := N) rfl fun u Ὦ => (show Ö G B u = 4 + (if u = x then 1 else 0) + (if u = y then 1 else 0) by
        by_cases Q : u = x; subst Q; simp [ὥ, ὕ]
        by_cases ὴ : u = y; subst ὴ; simp [ὥ.symm, έ]
        simp [Q, ὴ, j u (Í _ _ Ὦ) Q ὴ])
      simp only [Å, sum_const, Ê, ὦ, sum_ite_eq', E, ὤ, ↓reduceIte] at ὧ; omega
    have S : ė (Û G J) = 15 := by dsimp only [N] at ᾖ; omega
    obtain ⟨f, m, C, ᾃ, A⟩ := ἄ G q ὠ ᾄ ὗ S
    let ᾇ := (N.erase x).erase y
    have ᾕ : ᾇ.card = 2 := by rw [Ë (mem_erase.mpr ⟨ὥ.symm, ὤ⟩), Ë E, ὦ]
    obtain ⟨ᾙ, ά, Ὃ, M⟩ := Ă G ({x, y} : θ V) f
    obtain ⟨Ὡ, O, n, w⟩ := Ă G ᾇ f
    let g := ᾙ ++ Ὡ
    have ᾩ : Disjoint ({x, y} : θ V) ᾇ := disjoint_left.mpr fun z ᾱ ὧ => by
      simp only [mem_insert, mem_singleton] at ᾱ; rcases ᾱ with rfl | rfl
      · exact (ρ (ρ ὧ).2).1 rfl
      · exact (ρ ὧ).1 rfl
    have ή : ({x, y} : θ V) ∪ ᾇ = N := by
      ext z; simp only [ᾇ, mem_union, mem_insert, mem_singleton, mem_erase]
      exact ⟨fun h => by rcases h with (rfl | rfl) | ⟨_, _, h⟩; exact E; exact ὤ; exact h, fun h => by
        by_cases Ὅ : z = x; exact Or.inl (Or.inl Ὅ)
        by_cases Ὄ : z = y; exact Or.inl (Or.inr Ὄ); exact Or.inr ⟨Ὄ, Ὅ, h⟩⟩
    have ύ : g.Nodup := List.nodup_append.mpr ⟨ά, O, fun a ᾅ b Ᾱ e =>
      disjoint_left.mp ᾩ (Ὃ ▸ ω ᾅ) (e ▸ n ▸ ω Ᾱ)⟩
    have ὺ : g.toFinset = N := by rw [List.toFinset_append, Ὃ, n, ή]
    have Ὑ : ᾙ.length = 2 := by rw [← Ω ά, Ὃ, card_pair ὥ]
    have Ὕ : Ὡ.length = 2 := by rw [← Ω O, n, ᾕ]
    obtain ⟨k, l, ᾅ, L, ὼ, _⟩ := hfb g f ύ m ὺ C
    let ὓ := r :: g ++ f; let ὲ := è G f g
    have Ὗ : Û G ὓ = ã ὲ ϵ := by rw [← A]; exact ā G r g f ᾅ L ὢ
    obtain ⟨ᾟ, ᾞ, F⟩ : ∃ ᾟ ᾞ, ᾙ = [ᾟ, ᾞ] := by
      cases ᾙ with | nil => simp at Ὑ | cons a t => cases t with | nil => simp at Ὑ | cons b ᾲ => cases ᾲ with | nil => exact ⟨a, b, rfl⟩ | cons _ _ => simp at Ὑ
    let ᾆ := Ú (f.map fun z => decide (G.Adj ᾟ z)); let ŷ := Ú (f.map fun z => decide (G.Adj ᾞ z))
    let W := è G f Ὡ
    have I : ὲ = ᾆ :: ŷ :: W := by simp [ὲ, g, F, è, ᾆ, ŷ, W]
    have ᾓ : ᾆ ≤ ŷ := by rw [F] at M; simpa [è] using M
    have Ὓ : ∀ v ∈ ᾙ, Ú (f.map fun z => decide (G.Adj v z)) ∈ ϫ ϵ := fun v ᾴ => by
      have P : v ∈ ({x, y} : θ V) := Ὃ ▸ ω ᾴ
      have ᾳ : Ö G B v = 5 := by simp only [mem_insert, mem_singleton] at P; rcases P with rfl | rfl; exact ὕ; exact έ
      have ᾡ : v ∈ N := ή ▸ mem_union_left ᾇ P
      rw [← A]; exact (Ŧ _).mem_iff.mpr (Ἒ G ὢ m v (by
        have T := hcnt f m C v ᾡ; rw [ó G m] at T; dsimp only [Ö] at *; omega))
    have ὡ : ϝ ὲ (Þ ϵ) = Ψ 11 4 := by
      rw [← A, Ἔ G r g f k l ᾅ L ὢ]
      refine List.eq_replicate_iff.mpr ⟨by simp [ᾃ], fun d ᾪ => ?_⟩
      obtain ⟨z, ὒ, rfl⟩ := Δ ᾪ; have ὐ : z ∈ K := C ▸ ω ὒ
      exact j z (sdiff_subset ὐ) (fun h => (ξ ὐ).2 (mem_insert_of_mem (h ▸ E)))
        (fun h => (ξ ὐ).2 (mem_insert_of_mem (h ▸ ὤ)))
    have ὶ : ϙ ᾆ (Ψ 11 4) = some (Ý ŷ (ϝ W (Þ ϵ))) := by rw [← ὡ, I]; exact Ϛ ᾆ _
    have ᾀ : W ∈ Ϩ 2 (Ϫ ϵ) (Þ ϵ) (ϝ W (Þ ϵ)) := by
      rw [← Ὕ, ← A]; refine Ἓ G f Ὡ (Ϫ (Û G f)) (Ũ _) w fun c ᾔ => ?_
      obtain ⟨u, Ὦ, rfl⟩ := Δ ᾔ; have ὖ : u ∈ ᾇ := n ▸ ω Ὦ
      have ὑ : u ∈ N := ή ▸ mem_union_right _ ὖ
      exact (Ŧ _).mem_iff.mpr (Ἒ G ὢ m u (by
        have T := hcnt f m C u ὑ; have Ά := j u (Í _ _ ὑ) (ρ (ρ ὖ).2).1 (ρ ὖ).1
        rw [ó G m] at T; dsimp only [Ö] at *; omega))
    have ὸ : à 6 (ß ϵ) (ᾆ :: ŷ :: W) = true := by
      rw [← I, ← A]; exact ü G B 6 D g f (Ξ k).2
        (fun z ὒ => l ▸ ω (.tail _ (Γ ὒ))) ὼ
    have ᾰ := σ (σ (σ ἱ).1).2
    have ᾑ := χ (χ ᾰ.1 ᾆ (Ὓ ᾟ (by rw [F]; simp))) ŷ (Ὓ ᾞ (by rw [F]; simp))
    simp only [Nat.ble_eq.mpr ᾓ, τ, υ, ↓reduceIte, ὶ, Ϛ ŷ _] at ᾑ
    have ᾐ := χ ᾑ W ᾀ; simp only [ὸ, τ, Bool.false_or] at ᾐ
    obtain ⟨p, ᾣ, ᾤ⟩ := ψ ᾐ
    exact X ὓ p.2 k l (by rw [Ὗ, I, ← Ç ᾤ]; exact Æ (χ ᾰ.2 p ᾣ))
  · have o : y ∉ N := fun h => ᾏ (μ h).2
    have ὔ : y ∈ K := mem_sdiff.mpr ⟨ᾍ, by simp [Z.symm, o]⟩
    have ᾗ : (∑ u ∈ N, Ö G B u) = 17 := by
      have ὧ := É (s₁ := N) (s₂ := N) rfl fun u Ὦ => (show Ö G B u = 4 + if u = x then 1 else 0 by
        by_cases Q : u = x; subst Q; simp [ὕ]
        simp [Q, j u (Í _ _ Ὦ) Q (fun h => o (h ▸ Ὦ))])
      simp only [Å, sum_const, Ê, ὦ, sum_ite_eq', E, ↓reduceIte] at ὧ; omega
    have S : ė (Û G J) = 16 := by dsimp only [N] at ᾗ; omega
    obtain ⟨f, m, C, ᾃ, ᾂ⟩ := ἃ G q ὠ ᾄ ὗ S
    obtain ⟨Ὡ, O, n, w⟩ := Ă G (N.erase x) f
    let g := x :: Ὡ
    have ύ : g.Nodup := List.nodup_cons.mpr ⟨fun h => (ρ (n ▸ ω h)).1 rfl, O⟩
    have ὺ : g.toFinset = N := by rw [List.toFinset_cons, n, insert_erase E]
    have Ὕ : Ὡ.length = 3 := by rw [← Ω O, n, Ë E, ὦ]
    obtain ⟨k, l, ᾅ, L, ὼ, _⟩ := hfb g f ύ m ὺ C
    let ὓ := r :: g ++ f; let b := Û G f
    let ŷ := Ú (f.map fun z => decide (G.Adj x z)); let Ὢ := è G f Ὡ; let ὲ := ŷ :: Ὢ
    have Ὗ : Û G ὓ = ã ὲ b := ā G r g f ᾅ L ὢ
    obtain ⟨ᾝ, ὣ, Y⟩ := List.mem_iff_getElem.mp (Γ (C.symm ▸ ὔ))
    have ὡ : ϝ ὲ (Þ b) = (Ψ 11 4).set ᾝ 5 := by
      have ᾯ := Ἔ G r g f k l ᾅ L ὢ
      change ϝ ὲ (Þ b) = _ at ᾯ; rw [ᾯ]
      refine List.ext_getElem (by simp [ᾃ]) fun i ᾧ _ => by
        simp only [List.getElem_map]; have hilt : i < f.length := by simpa using ᾧ
        have ὐ : f[i]'hilt ∈ K := C ▸ ω (List.getElem_mem hilt)
        have Ὅ : f[i]'hilt ≠ x := fun h => (ξ ὐ).2 (mem_insert_of_mem (h ▸ E))
        by_cases ό : i = ᾝ
        · subst ό; rw [Y, έ, List.getElem_set_self]
        · have Ὄ : f[i]'hilt ≠ y := fun h => ό (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp m) (show f[(⟨i, hilt⟩ : Fin f.length)] = f[(⟨ᾝ, ὣ⟩ : Fin f.length)] from h.trans Y.symm)))
          rw [j _ (sdiff_subset ὐ) Ὅ Ὄ, List.getElem_set_ne (Ne.symm ό), List.getElem_replicate]
    have ᾁ : ŷ ∈ ϫ b := (Ŧ _).mem_iff.mpr (Ἒ G ὢ m x (by
      have T := hcnt f m C x E; rw [ó G m] at T; dsimp only [Ö] at *; omega))
    have ώ : Ὢ ∈ Ϩ 3 (Ϫ b) (Þ b) (ϝ Ὢ (Þ b)) := by
      rw [← Ὕ]; refine Ἓ G f Ὡ (Ϫ b) (Ũ _) w fun c ᾔ => ?_
      obtain ⟨u, Ὦ, rfl⟩ := Δ ᾔ; have Ὥ : u ∈ N.erase x := n ▸ ω Ὦ
      have ὑ := (ρ Ὥ).2
      exact (Ŧ _).mem_iff.mpr (Ἒ G ὢ m u (by
        have T := hcnt f m C u ὑ; have Ά := j u (Í _ _ ὑ) (ρ Ὥ).1 (fun h => o (h ▸ ὑ))
        rw [ó G m] at T; dsimp only [Ö] at *; omega))
    have ὸ := ü G B 6 D g f (Ξ k).2
      (fun z ὒ => l ▸ ω (.tail _ (Γ ὒ))) ὼ
    obtain ⟨ᾉ, ᾦ⟩ := ἵ b ᾂ ᾝ (by omega) ŷ ᾁ _ (by rw [← ὡ]; exact Ϛ ŷ _) Ὢ ώ ὸ
    exact X ὓ ᾉ k l (by rw [Ὗ]; exact ᾦ)
lemma ἷ (G : η (Fin 20)) [ε G.Adj]
    (F : (Ð G) 3) (R : (Ð Gᶜ) 7) (v : Fin 20)
    (b : δ (Fin 20)) (n : b.Nodup) (L : b.toFinset = (Î Gᶜ) v)
    (U val T f c Q : ℕ) (V : (Ï G) v = f)
    (o : (∑ u ∈ (Î G) v, (Ï G) u) ≤ c + f)
    (C : ş (Û G b) U val T f c Q = true) : False := by
  let N := (Î G) v; let B := (Î Gᶜ) v
  have A : N.card = f := by rw [(Ò G), V]
  have j : Ù G univ 7 := Ϻ G R
  have r : Ù G B 6 := Ἕ G R v
  let d := N.toList
  have m := nodup_toList N; have K : d.toFinset = N := by ext x; simp [d]
  have J : d.length = f := by rw [← Ω m, K, A]
  have O : ∀ x ∈ d, G.Adj v x := fun x l => ((Ñ G) v x).mp (show x ∈ N from K ▸ ω l)
  have s : ∀ x ∈ b, ¬ G.Adj v x := fun x l => (((Ñ Gᶜ) v x).mp (L ▸ ω l)).2
  let p := è G b d
  have I := ü G univ 7 j d b
    (List.nodup_append.mpr ⟨m, n, fun x l y q e => s y q (e ▸ O x l)⟩) (subset_univ _)
    (by rw [G.isClique_compl]; intro x l y q D; exact (Õ G) F v (O x (Γ l)) (O y (Γ q)) D)
  have t : ∀ a ∈ p, ∃ k < 6, (a, k) ∈ ß (Û G b) := fun a M => by
    obtain ⟨x, _, rfl⟩ := Δ M; let S := b.toFinset.filter (G.Adj x)
    have P : S ⊆ B := by dsimp only [S, B]; rw [← L]; exact Í ..
    exact ⟨S.card, r S P (û G F _ x),
      by dsimp only [S]; rw [ø G b x]; exact ù G b n _ (Í ..) (û G F _ x)⟩
  have z : (p.map (Ü (Û G b).length)).sum ≤ c := by
    have w : p.map (Ü (Û G b).length) = d.map (Ö G B) := by
      simp only [p, è, List.map_map]
      exact Ì fun x _ => by simp only [Function.comp_def, ë, ð]; change é G b x = _; rw [ó G n, L]
    rw [w, ← List.sum_toFinset _ m, K]
    have g := sum_le_sum fun u (W : u ∈ N) => (show Ö G B u + 1 ≤ (Ï G) u by
      have E := ((Ñ G) v u).mp W
      have i : v ∉ B.filter (G.Adj u) := fun h => (((Ñ Gᶜ) v v).mp (μ h).1).1 rfl
      have hc' := card_le_card (show insert v (B.filter (G.Adj u)) ⊆ (Î G) u from fun y q =>
        ((Ñ G) u y).mpr ((mem_insert.mp q).elim (fun e => e ▸ E.symm) fun h => (μ h).2))
      rw [Ã i, (Ò G)] at hc'; exact hc')
    rw [Å] at g; simp only [sum_const, Ê, mul_one, A] at g
    change (∑ u ∈ N, (Ï G) u) ≤ c + f at o
    change (∑ u ∈ N, Ö G B u) ≤ c; omega
  exact Š (Û G b) p U val T f c Q C (by simp [p, è, J]) z t I
theorem Ἰ (G : η (Fin 20)) [ε G.Adj]
    (o : (Ð G) 3) (F : (Ð Gᶜ) 7) (v : Fin 20) (A : (Ï G) v = 3)
    (f : (∑ x ∈ (Î Gᶜ) v, Ö G ((Î Gᶜ) v) x) ≤ 66)
    (l : (∑ x ∈ (Î Gᶜ) v, Ö G ((Î Gᶜ) v) x) + 2 * (∑ u ∈ (Î G) v, (Ï G) u) ≤ 86) : False := by
  let B := (Î Gᶜ) v
  have i : B.card = 16 := by have h := (Ô G) v; change B.card = 20 - 1 - (Ï G) v at h; omega
  have c : Ù G B 6 := Ἕ G F v
  have b : ∃ (a : δ (Fin 20)) (n val m k : ℕ),
      a.Nodup ∧ a.toFinset = B ∧ ş (Û G a) n val m 3 (40 - ė (Û G a)) k = true := by
    by_cases g : ∃ x ∈ B, Ö G B x ≤ 3
    · obtain ⟨a, n, val, m, k, d, j, _, b⟩ := Ϙ G o B i f c (fun _ => g) (ἀ G o)
      exact ⟨a, n, val, m, k, d, j, b⟩
    · push Not at g
      have e : ∀ x ∈ B, 4 ≤ Ö G B x := fun x w => by have := g x w; omega
      have C : 64 ≤ ∑ x ∈ B, Ö G B x := calc 64 = ∑ _ ∈ B, 4 := by simp [i]
        _ ≤ _ := sum_le_sum e
      have q : Even (∑ x ∈ B, Ö G B x) :=
        ⟨ė (Û G B.toList), by have := ł G (B := B) (nodup_toList B) (by ext z; simp); omega⟩
      obtain ⟨L, J⟩ := q
      rcases (show (∑ x ∈ B, Ö G B x) = 64 ∨ (∑ x ∈ B, Ö G B x) = 66 by have h66' : (∑ x ∈ B, Ö G B x) ≤ 66 := f; omega) with K | D
      · have p : ∀ x ∈ B, Ö G B x = 4 := fun x w => by
          by_contra E
          have : 64 < ∑ y ∈ B, Ö G B y := calc 64 = ∑ _ ∈ B, 4 := by simp [i]
            _ < _ := sum_lt_sum e ⟨x, w, by have := e x w; omega⟩
          omega
        obtain ⟨a, d, j, b⟩ := ἳ G o B i c p
        have s : ė (Û G a) = 32 := by have := ł G d j; omega
        exact ⟨a, 0, 0, 7, 46, d, j, by rw [s]; exact b⟩
      · obtain ⟨a, n, val, m, k, d, j, b⟩ := ἶ G o B i c e D
        have r : ė (Û G a) = 33 := by have := ł G d j; omega
        exact ⟨a, n, val, m, k, d, j, by rw [r]; exact b⟩
  obtain ⟨a, n, val, m, k, d, j, t⟩ := b
  have I := ł G d j
  change (∑ x ∈ B, Ö G B x) + 2 * (∑ u ∈ (Î G) v, (Ï G) u) ≤ 86 at l
  exact ἷ G o F v a d j n val m 3 (40 - ė (Û G a)) k A (by omega) t
theorem Ἱ (G : η (Fin 20)) [ε G.Adj]
    (i : (Ð G) 3) (j : (Ð Gᶜ) 7) (v : Fin 20) (f : (Ï G) v = 4)
    (a : (∑ x ∈ (Î Gᶜ) v, Ö G ((Î Gᶜ) v) x) ≤ 52)
    (c : (∑ x ∈ (Î Gᶜ) v, Ö G ((Î Gᶜ) v) x) + 2 * (∑ u ∈ (Î G) v, (Ï G) u) ≤ 86) : False := by
  let B := (Î Gᶜ) v
  have g : B.card = 15 := by have h := (Ô G) v; change B.card = 20 - 1 - (Ï G) v at h; omega
  obtain ⟨b, o, val, n, m, d, k, _, e⟩ := Ἑ G i B g a (Ἕ G j v)
  have l := ł G d k
  change (∑ x ∈ B, Ö G B x) + 2 * (∑ u ∈ (Î G) v, (Ï G) u) ≤ 86 at c
  exact ἷ G i j v b d k o val n 4 (39 - ė (Û G b)) m f (by omega) e
section Elem
open scoped Classical
lemma Ἲ {n k m : ℕ} (c : (ç Ŀ k n (k - 1)).all (fun g => Nat.ble m (ė g)) = true) :
    ∀ G : η (Fin n), (Ð G) 3 → (Ð Gᶜ) k → 2 * m ≤ ∑ x : Fin n, (Ï G) x := fun G e j => by
  have f := Ϻ G j
  obtain ⟨l, d, b, a⟩ := ć G e Ŀ (ŀ G) k univ (k - 1) f
    (by rintro ⟨x, i⟩; have := f (univ.filter (G.Adj x)) (Í ..) (û G e univ x); exact ⟨x, i, by dsimp only [Ö]; omega⟩)
  simp only [card_univ, Fintype.card_fin] at a
  have o := È (χ c _ a)
  have p := ł G d b
  have h : (∑ x : Fin n, Ö G univ x) = ∑ x : Fin n, (Ï G) x :=
    É rfl fun x _ => by simp only [Ö]; rw [← (Ó G), (Ò G)]
  omega
lemma Ἳ : ∀ G : η (Fin 11), (Ð G) 3 → (Ð Gᶜ) 5 → 30 ≤ ∑ x : Fin 11, (Ï G) x :=
  Ἲ (m := 15) (List.all_eq_true.mpr fun g a => (σ (σ (χ Ϲ.1 g a)).1).1)
lemma Ἴ : ∀ G : η (Fin 12), (Ð G) 3 → (Ð Gᶜ) 5 → 40 ≤ ∑ x : Fin 12, (Ï G) x :=
  Ἲ (m := 20) (List.all_eq_true.mpr fun g a => χ Ϲ.2.2.2.2.2 g (Æ (χ Ŕ g a)))
lemma Ἵ : ∀ G : η (Fin 13), (Ð G) 3 → (Ð Gᶜ) 5 → 52 ≤ ∑ x : Fin 13, (Ï G) x :=
  Ἲ (m := 26) (List.all_eq_true.mpr fun g a => by rw [Æ (χ œ g a)]; rfl)
lemma Ἶ {n k : ℕ} (G : η (Fin n)) (a : (Ð G) 3) (b : (Ð Gᶜ) k) (v : Fin n) : (Ï G) v < k := by
  by_contra! h
  exact b.mono h ((Î G) v) ⟨by rw [G.coe_neighborFinset, G.isClique_compl]; exact (Õ G) a v, rfl⟩
lemma Ἷ {n : ℕ} (G : η (Fin n)) : Even (∑ x : Fin n, (Ï G) x) :=
  ⟨G.edgeFinset.card, by rw [G.sum_degrees_eq_twice_card_edges]; ring⟩
lemma ὀ {n : ℕ} (G : η (Fin n)) (v : Fin n) : ((Î Gᶜ) v).card + (Ï G) v + 1 = n := by
  have h : ((Î Gᶜ) v).card = (Ï Gᶜ) v := rfl
  rw [h, (Ô G), Fintype.card_fin]
  have := G.degree_lt_card_verts v; simp only [Fintype.card_fin] at this; change (Ï G) v < n at this
  have := Fin.pos v; omega
lemma ὁ {n : ℕ} (G : η (Fin n)) (w : (Ð G) 3) (v : Fin n) :
    (∑ x ∈ (Î Gᶜ) v, Ö G ((Î Gᶜ) v) x) + 2 * (∑ u ∈ (Î G) v, (Ï G) u) = ∑ x : Fin n, (Ï G) x := by
  let N := (Î G) v; let B := (Î Gᶜ) v
  have D : Disjoint ({v} : θ (Fin n)) N := disjoint_singleton_left.mpr (by simp [N])
  have C : Disjoint ({v} ∪ N) B := disjoint_left.mpr fun x c f => by
    have h := ((Ñ Gᶜ) v x).mp f
    rcases mem_union.mp c with c | c; exact h.1 (mem_singleton.mp c).symm; exact h.2 (((Ñ G) v x).mp c)
  have m : ({v} : θ (Fin n)) ∪ N ∪ B = univ := by
    ext x; simp only [N, B, mem_union, mem_singleton, (Ñ G), (Ñ Gᶜ), compl_adj, mem_univ, iff_true]
    by_cases e : x = v; exact Or.inl (Or.inl e)
    by_cases a : G.Adj v x; exact Or.inl (Or.inr a); exact Or.inr ⟨Ne.symm e, a⟩
  have r : (∑ x : Fin n, (Ï G) x) = (Ï G) v + (∑ u ∈ N, (Ï G) u) + ∑ x ∈ B, (Ï G) x := by
    rw [← m, sum_union C, sum_union D, sum_singleton]
  have p : ∀ x ∈ B, (Ï G) x = Ö G B x + Ö G N x := fun x t => by
    have j := ((Ñ Gᶜ) v x).mp t
    have A : Disjoint (B.filter (G.Adj x)) (N.filter (G.Adj x)) := disjoint_left.mpr fun y c f =>
      (((Ñ Gᶜ) v y).mp (μ c).1).2 (((Ñ G) v y).mp (μ f).1)
    have q : (Î G) x = B.filter (G.Adj x) ∪ N.filter (G.Adj x) := by
      ext y; simp only [B, N, mem_union, mem_filter, (Ñ G), (Ñ Gᶜ), compl_adj]
      refine ⟨fun d => ?_, fun h => h.elim And.right And.right⟩
      by_cases e : y = v; exact (j.2 (e ▸ d).symm).elim
      by_cases a : G.Adj v y; exact Or.inr ⟨a, d⟩; exact Or.inl ⟨⟨Ne.symm e, a⟩, d⟩
    rw [← (Ò G), q, card_union_of_disjoint A]
  have o : ∀ u ∈ N, (Ï G) u = 1 + Ö G B u := fun u m => by
    have g := ((Ñ G) v u).mp m
    have l : v ∉ B.filter (G.Adj u) := fun h => (((Ñ Gᶜ) v v).mp (μ h).1).1 rfl
    have q : (Î G) u = insert v (B.filter (G.Adj u)) := by
      ext y; simp only [B, mem_insert, mem_filter, (Ñ G), (Ñ Gᶜ), compl_adj]
      refine ⟨fun i => ?_, fun h => h.elim (fun e => e ▸ g.symm) And.right⟩
      by_cases e : y = v; exact Or.inl e
      exact Or.inr ⟨⟨Ne.symm e, fun k => w _ (is3Clique_triple_iff.mpr ⟨g, k, i⟩)⟩, i⟩
    rw [← (Ò G), q, Ã l]; dsimp only [Ö]; omega
  have c := É (s₁ := B) rfl p; rw [Å] at c
  have f := É (s₁ := N) rfl o; rw [Å, sum_const, Ê, mul_one] at f; dsimp only [N] at f; rw [(Ò G)] at f
  have z : (∑ a ∈ B, Ö G N a) = ∑ b ∈ N, Ö G B b := by
    simp only [Ö, card_filter]; rw [sum_comm]
    exact É rfl fun b _ => É rfl fun a _ => by simp only [G.adj_comm]
  dsimp only [N, B] at *; omega
lemma ὂ {n : ℕ} (G : η (Fin n)) (b : (Ð G) 3) :
    (∑ v : Fin n, ∑ x ∈ (Î Gᶜ) v, Ö G ((Î Gᶜ) v) x) +
      2 * (∑ v : Fin n, (Ï G) v * (Ï G) v) = n * (∑ x : Fin n, (Ï G) x) := by
  have a : (∑ v : Fin n, ∑ u ∈ (Î G) v, (Ï G) u) = ∑ u : Fin n, (Ï G) u * (Ï G) u := by
    calc _ = ∑ v : Fin n, ∑ u : Fin n, if G.Adj v u then (Ï G) u else 0 := É rfl fun v _ => by rw [(Ó G), sum_filter]
      _ = ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then (Ï G) u else 0 := by rw [sum_comm]; exact É rfl fun u _ => É rfl fun v _ => by simp only [G.adj_comm]
      _ = _ := É rfl fun u _ => by rw [← sum_filter, ← (Ó G), sum_const, Ê, (Ò G)]
  rw [← a, mul_sum, ← Å]
  calc _ = ∑ _v : Fin n, ∑ x : Fin n, (Ï G) x := É rfl fun v _ => ὁ G b v
    _ = _ := by simp
lemma ὃ {n m k : ℕ} (G : η (Fin n)) (q : (Ð G) 3)
    (B : θ (Fin n)) (o : B.card = m) (g : ∀ s : θ (Fin n), s ⊆ B → ¬ Gᶜ.IsNClique k s) :
    ∃ (H : η (Fin m)), (Ð H) 3 ∧ (Ð Hᶜ) k ∧ (∑ i : Fin m, (Ï H) i) = ∑ x ∈ B, Ö G B x := by
  let e : Fin m ≃ B := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using o)).symm
  let f : Fin m ↪ Fin n := ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  let H : η (Fin m) := G.comap f
  refine ⟨H, CliqueFree.comap (SimpleGraph.Embedding.comap f G).isContained q, fun s p => ?_, ?_⟩
  · refine g (s.map f) (fun x d => by obtain ⟨i, _, rfl⟩ := mem_map.mp d; exact (e i).property)
      ⟨fun x d y c b => ?_, (card_map _).trans p.card_eq⟩
    obtain ⟨i, r, rfl⟩ := mem_map.mp d; obtain ⟨j, l, rfl⟩ := mem_map.mp c
    exact ⟨b, (p.isClique r l (fun h => b (congrArg f h))).2⟩
  · have t : ∀ i : Fin m, (Ï H) i = Ö G B (e i).val := fun i => by
      rw [← (Ò H), (Ó H)]
      refine card_bij (fun j _ => (e j).val) (fun j l => ν ⟨(e j).property, (μ l).2⟩)
        (fun _ _ _ _ h => e.injective (Subtype.ext h)) (fun y c => ?_)
      obtain ⟨a, u⟩ := μ c
      exact ⟨e.symm ⟨y, a⟩, ν ⟨mem_univ _, by change G.Adj (e i).val (e (e.symm ⟨y, a⟩)).val; simpa using u⟩, by simp⟩
    calc ∑ i : Fin m, (Ï H) i = ∑ i : Fin m, Ö G B (e i).val := É rfl fun i _ => t i
      _ = ∑ x : B, Ö G B x.val := Equiv.sum_comp e (fun x => Ö G B x.val)
      _ = ∑ x ∈ B, Ö G B x := sum_coe_sort B _
lemma ὄ {n k : ℕ} (G : η (Fin n)) (d : (Ð Gᶜ) (k + 1)) (v : Fin n) :
    ∀ s : θ (Fin n), s ⊆ (Î Gᶜ) v → ¬ Gᶜ.IsNClique k s := fun s c a =>
  d (insert v s) (a.insert fun w b => ((Ñ Gᶜ) v w).mp (c b))
lemma ὅ {n m k t : ℕ} (G : η (Fin n)) (b : (Ð G) 3)
    (c : (Ð Gᶜ) (k + 1)) (v : Fin n) (a : ((Î Gᶜ) v).card = m)
    (d : ∀ H : η (Fin m), (Ð H) 3 → (Ð Hᶜ) k → t ≤ ∑ i : Fin m, (Ï H) i) :
    t ≤ ∑ x ∈ (Î Gᶜ) v, Ö G ((Î Gᶜ) v) x := by
  obtain ⟨H, g, f, e⟩ := ὃ G b ((Î Gᶜ) v) a (ὄ G c v)
  rw [← e]; exact d H g f
lemma Ὀ {n m k : ℕ} (G : η (Fin n)) (d : (Ð G) 3)
    (g : (Ð Gᶜ) (k + 1)) (v : Fin n) (f : ∀ H : η (Fin m), ¬ ((Ð H) 3 ∧ (Ð Hᶜ) k)) :
    ((Î Gᶜ) v).card < m := by
  by_contra! a; obtain ⟨B, b, c⟩ := exists_subset_card_eq a
  obtain ⟨H, i, h, _⟩ := ὃ G d B c (fun s e => ὄ G g v s (e.trans b))
  exact f H ⟨i, h⟩
lemma Ὁ (G : η (Fin 17)) (b : (Ð G) 3) (c : (Ð Gᶜ) 6) : 76 ≤ ∑ x : Fin 17, (Ï G) x := by
  have d : ∀ v : Fin 17, 48 + 6 * (Ï G) v ≤ (∑ x ∈ (Î Gᶜ) v, Ö G ((Î Gᶜ) v) x) + 2 * ((Ï G) v * (Ï G) v) := fun v => by
    have := Ἶ G b c v; have := ὀ G v; have := Ὀ G b c v ἂ
    rcases (show (Ï G) v = 3 ∨ (Ï G) v = 4 ∨ (Ï G) v = 5 by omega) with h | h | h
    · have := ὅ G b c v (by omega) Ἵ; rw [h]; omega
    · have := ὅ G b c v (by omega) Ἴ; rw [h]; omega
    · have := ὅ G b c v (by omega) Ἳ; rw [h]; omega
  have e := ὂ G b
  have a := sum_le_sum fun v (_ : v ∈ univ) => d v
  rw [Å, Å, ← mul_sum, ← mul_sum] at a; simp at a
  obtain ⟨k, f⟩ := Ἷ G; omega
lemma Ὂ (G : η (Fin 18)) (b : (Ð G) 3) (c : (Ð Gᶜ) 6) : 90 ≤ ∑ x : Fin 18, (Ï G) x := by
  have e : ∀ v : Fin 18, (Ï G) v = 4 ∨ (Ï G) v = 5 := fun v => by
    have := Ἶ G b c v; have := ὀ G v; have := Ὀ G b c v ἂ; omega
  have d : ∀ u : Fin 18, 60 + 6 * (Ï G) u ≤ (∑ x ∈ (Î Gᶜ) u, Ö G ((Î Gᶜ) u) x) + 2 * ((Ï G) u * (Ï G) u) := fun u => by
    have := ὀ G u
    rcases e u with h | h
    · have := ὅ G b c u (by omega) Ἵ; rw [h]; omega
    · have := ὅ G b c u (by omega) Ἴ; rw [h]; omega
  have f := ὂ G b
  have a := sum_le_sum fun u (_ : u ∈ univ) => d u
  rw [Å, Å, ← mul_sum, ← mul_sum] at a; simp at a; omega
theorem sol :
    ∀ Q : η (Fin 20), (Ð Q) 3 →
      (∑ x : Fin 20, (univ.filter (Q.Adj x)).card) < 88 → ∃ s, Q.IsNIndepSet 7 s := by
  intro Q c ά; by_contra U
  have C : (Ð Qᶜ) 7 := fun s L => U ⟨s, by rw [← Q.isClique_compl]; exact L.isClique, L.card_eq⟩
  simp only [show ∀ x : Fin 20, (univ.filter (Q.Adj x)).card = (Ï Q) x from fun x => by rw [← (Ó Q), (Ò Q)]] at ά
  obtain ⟨k, ᾗ⟩ := Ἷ Q
  have q : ∀ v : Fin 20, 2 ≤ (Ï Q) v ∧ (Ï Q) v ≤ 6 := fun v => by
    have := Ἶ Q c C v; have := ὀ Q v
    have ᾁ : 2 ≤ (Ï Q) v := by
      by_contra! A; obtain ⟨Z, ί, ὢ⟩ := exists_subset_card_eq (show 18 ≤ ((Î Qᶜ) v).card by omega)
      obtain ⟨H, Ὄ, ὸ, ᾔ⟩ := ὃ Q c Z ὢ (fun s L => ὄ Q C v s (L.trans ί))
      have ᾐ := Ὂ H Ὄ ὸ
      have ᾋ : (∑ x ∈ Z, Ö Q Z x) ≤ ∑ x : Fin 20, (Ï Q) x :=
        (sum_le_sum fun x _ => by rw [← (Ò Q), (Ó Q)]; exact card_le_card (filter_subset_filter _ (subset_univ _))).trans
          (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
      omega
    omega
  have M : ∀ v : Fin 20, 3 ≤ (Ï Q) v := fun v => by
    by_contra! ᾀ; have Ὣ : (Ï Q) v = 2 := by have := q v; omega
    have ᾆ := ὅ Q c C v (by have := ὀ Q v; omega) Ὁ
    have o := ὁ Q c v
    have S : ∃ u ∈ (Î Q) v, (Ï Q) u = 2 := by
      by_contra r; push Not at r
      have : 6 ≤ ∑ u ∈ (Î Q) v, (Ï Q) u :=
        calc 6 = ∑ _ ∈ (Î Q) v, 3 := by rw [sum_const, (Ò Q), Ὣ]; simp
          _ ≤ _ := sum_le_sum fun u m => by have := q u; have := r u m; omega
      omega
    obtain ⟨u, Ὥ, Ὧ⟩ := S; have P := ((Ñ Q) v u).mp Ὥ
    have I : v ∈ (Î Q) u := ((Ñ Q) u v).mpr P.symm
    have := ὅ Q c C u (by have := ὀ Q u; omega) Ὁ
    have := ὁ Q c u
    obtain ⟨w, n⟩ := card_eq_one.mp (show (((Î Q) u).erase v).card = 1 by rw [Ë I, (Ò Q), Ὧ])
    have ὐ : w ∈ ((Î Q) u).erase v := by rw [n]; simp
    have ὧ := (ρ ὐ).1; have ὔ := ((Ñ Q) u w).mp (ρ ὐ).2
    have ᾊ : (Ï Q) w ≤ 3 := by have ὖ := add_sum_erase ((Î Q) u) (fun z => (Ï Q) z) I; rw [n, sum_singleton] at ὖ; omega
    let B := (Î Qᶜ) v
    have ὢ : B.card = 17 := by have := ὀ Q v; dsimp only [B]; omega
    have ὑ : w ∈ B := ((Ñ Qᶜ) v w).mpr ⟨ὧ.symm, fun h => c _ (is3Clique_triple_iff.mpr ⟨P, h, ὔ⟩)⟩
    have ύ : Ö Q B w ≤ 2 := by
      have Ὦ : u ∉ B.filter (Q.Adj w) := fun h => (((Ñ Qᶜ) v u).mp (μ h).1).2 P
      have d : insert u (B.filter (Q.Adj w)) ⊆ (Î Q) w := fun z l => ((Ñ Q) w z).mpr
        ((mem_insert.mp l).elim (fun e => e ▸ ὔ.symm) (fun h => (μ h).2))
      have := card_le_card d; rw [Ã Ὦ, (Ò Q)] at this; dsimp only [Ö] at *; omega
    let R := B \ insert w (B.filter (Q.Adj w))
    have ή : 14 ≤ R.card := by
      have N := Ä (insert_subset ὑ (Í (Q.Adj w) B))
      rw [Ã (by simp)] at N; change R.card + (Ö Q B w + 1) = B.card at N; omega
    obtain ⟨ὺ, V, W⟩ := exists_subset_card_eq ή
    obtain ⟨K, Y, X, _⟩ := ὃ Q c ὺ W fun s L F => by
      have Ὑ := L.trans V
      have ᾓ : Qᶜ.IsNClique 6 (insert w s) := F.insert fun z l => by
        have h := ξ (Ὑ l)
        exact ⟨fun e => h.2 (mem_insert.mpr (Or.inl e.symm)), fun a => h.2 (mem_insert.mpr (Or.inr (ν ⟨h.1, a⟩)))⟩
      exact C _ (ᾓ.insert fun z l => (mem_insert.mp l).elim (fun e => e ▸ ((Ñ Qᶜ) v w).mp ὑ)
        (fun h => ((Ñ Qᶜ) v z).mp (ξ (Ὑ h)).1))
    exact ἂ K ⟨Y, X⟩
  let Ġ := univ.filter fun v : Fin 20 => (Ï Q) v = 3
  have i : ∀ v : Fin 20, 4 ≤ (Ï Q) v := fun v => by
    by_contra! ώ; have p : (Ï Q) v = 3 := by have := M v; omega
    by_cases t : ∃ x ∈ Ġ, Ö Q Ġ x ≤ 2
    · obtain ⟨x, Ὃ, ᾈ⟩ := t; have D := (μ Ὃ).2
      have ᾃ : 10 ≤ ∑ u ∈ (Î Q) x, (Ï Q) u := by
        have A := sum_le_sum fun u (_ : u ∈ (Î Q) x) =>
          (show 4 ≤ (Ï Q) u + if (Ï Q) u = 3 then 1 else 0 by have := M u; split_ifs <;> omega)
        simp only [Å, ← card_filter, sum_const, Ê, (Ò Q), D] at A
        have ό : ((Î Q) x).filter (fun u => (Ï Q) u = 3) = Ġ.filter (Q.Adj x) := by
          ext u; simp only [Ġ, mem_filter, (Ñ Q), mem_univ, true_and]; exact and_comm
        rw [ό] at A; change 12 ≤ (∑ u ∈ (Î Q) x, (Ï Q) u) + Ö Q Ġ x at A; omega
      have := ὁ Q c x
      exact Ἰ Q c C x D (by omega) (by omega)
    · push Not at t
      have g : ∀ x ∈ Ġ, (Î Q) x ⊆ Ġ := fun x Ὃ => by
        have D := (μ Ὃ).2; have ᾔ := t x Ὃ
        have E : Ġ.filter (Q.Adj x) = (Î Q) x := eq_of_subset_of_card_le
          (fun u m => ((Ñ Q) x u).mpr (μ m).2)
          (by rw [(Ò Q), D]; change 3 ≤ Ö Q Ġ x; omega)
        rw [← E]; exact Í ..
      let T := univ \ Ġ
      have ᾍ : T.card ≤ 8 := by
        by_contra! ᾑ; obtain ⟨ᾖ, ὠ, ὡ⟩ := exists_subset_card_eq ᾑ
        have Ὢ : v ∈ Ġ := ν ⟨mem_univ _, p⟩
        have y : (Î Q) v ⊆ Ġ := g v Ὢ
        obtain ⟨K, Y, X, _⟩ := ὃ Q c ᾖ ὡ (k := 4) fun s L F => by
          have ὗ := L.trans ὠ
          have έ : Disjoint ((Î Q) v) s := disjoint_left.mpr fun z Ὄ A => (ξ (ὗ A)).2 (y Ὄ)
          have r : ∀ u ∈ (Î Q) v, ∀ z ∈ s, ¬ Q.Adj u z := fun u m z l ὴ =>
            (ξ (ὗ l)).2 (g u (y m) (((Ñ Q) u z).mpr ὴ))
          refine C ((Î Q) v ∪ s) ⟨fun a ὴ b ᾌ Ὗ => ⟨Ὗ, fun j => ?_⟩,
            by rw [card_union_of_disjoint έ, (Ò Q), p, F.card_eq]⟩
          rcases mem_union.mp (mem_coe.mp ὴ) with ha1 | ha2 <;> rcases mem_union.mp (mem_coe.mp ᾌ) with Ὕ | Ὓ
          · exact c _ (is3Clique_triple_iff.mpr ⟨((Ñ Q) v a).mp ha1, ((Ñ Q) v b).mp Ὕ, j⟩)
          · exact r a ha1 b Ὓ j
          · exact r b Ὕ a ha2 j.symm
          · exact (F.isClique ha2 Ὓ Ὗ).2 j
        exact ἁ K ⟨Y, X⟩
      have ᾏ : (∑ u ∈ (Î Q) v, (Ï Q) u) = 9 := calc
        _ = ∑ _ ∈ (Î Q) v, 3 := É rfl fun u m => (μ (g v (ν ⟨mem_univ _, p⟩) m)).2
        _ = 9 := by rw [sum_const, Ê, (Ò Q), p]
      have o := ὁ Q c v
      have ὥ : 67 ≤ ∑ x ∈ (Î Qᶜ) v, Ö Q ((Î Qᶜ) v) x := by
        by_contra! ὲ; exact Ἰ Q c C v p (by omega) (by omega)
      have ὕ : ∑ x : Fin 20, (Ï Q) x ≤ 3 * Ġ.card + 6 * T.card := by
        have m : Ġ ∪ T = univ := by ext x; simp [T]
        rw [← m, sum_union sdiff_disjoint.symm]
        have Ὄ : ∑ x ∈ Ġ, (Ï Q) x = 3 * Ġ.card := calc _ = ∑ _ ∈ Ġ, 3 := É rfl fun x Ὃ => (μ Ὃ).2
          _ = 3 * Ġ.card := by simp [mul_comm]
        have A : ∑ x ∈ T, (Ï Q) x ≤ 6 * T.card := calc _ ≤ ∑ _ ∈ T, 6 := sum_le_sum fun x _ => (q x).2
          _ = 6 * T.card := by simp [mul_comm]
        change (∑ x ∈ Ġ, (Ï Q) x) + (∑ x ∈ T, (Ï Q) x) ≤ 3 * Ġ.card + 6 * T.card; omega
      have ᾎ : Ġ.card + T.card = 20 := by have := Ä (subset_univ Ġ); simp at this; dsimp only [T]; omega
      omega
  let O := univ.filter fun v : Fin 20 => 5 ≤ (Ï Q) v
  have ᾄ : O.card ≤ 6 := by
    have A := sum_le_sum fun v (_ : v ∈ univ) => (show 4 + (if 5 ≤ (Ï Q) v then 1 else 0) ≤ (Ï Q) v by have := i v; split_ifs <;> omega)
    simp only [Å, ← card_filter, sum_const, card_univ, Fintype.card_fin, Ê] at A
    change 20 * 4 + O.card ≤ ∑ x : Fin 20, (Ï Q) x at A; omega
  have ᾅ : O.card = 0 := by
    by_contra ὰ; obtain ⟨w, ὤ⟩ := card_pos.mp (Nat.pos_of_ne_zero ὰ); have ᾉ := (μ ὤ).2
    have d : ∀ z ∈ O, (Î Q) z ⊆ O.erase z := fun z l v ὒ => mem_erase.mpr
      ⟨(Q.ne_of_adj (((Ñ Q) z v).mp ὒ)).symm, ν ⟨mem_univ _, by
        by_contra! ὼ; have ὓ : (Ï Q) v = 4 := by have := i v; omega
        have G : z ∈ (Î Q) v := ((Ñ Q) v z).mpr (((Ñ Q) z v).mp ὒ).symm
        have ὖ := add_sum_erase ((Î Q) v) (fun u => (Ï Q) u) G
        have ᾕ : 12 ≤ ∑ u ∈ ((Î Q) v).erase z, (Ï Q) u :=
          calc 12 = ∑ _ ∈ ((Î Q) v).erase z, 4 := by rw [sum_const, Ë G, (Ò Q), ὓ]; simp
            _ ≤ _ := sum_le_sum fun u _ => i u
        have o := ὁ Q c v; have ᾇ := (μ l).2
        exact Ἱ Q c C v ὓ (by omega) (by omega)⟩⟩
    have Ὡ : (O.erase w).card = 5 := by
      have Ὄ := card_le_card (d w ὤ); have A := Ë ὤ; rw [(Ò Q)] at Ὄ; omega
    have E : (Î Q) w = O.erase w := eq_of_subset_of_card_le (d w ὤ) (by rw [(Ò Q), Ὡ]; omega)
    obtain ⟨u, m⟩ := card_pos.mp (show 0 < ((Î Q) w).card by rw [(Ò Q)]; omega)
    have Ὠ := ((Ñ Q) w u).mp m; have J := (ρ (E ▸ m)).2
    have ὶ : (Î Q) u ⊆ {w} := fun z l => mem_singleton.mpr (by
      by_contra ὦ; have Ὤ := ((Ñ Q) u z).mp l
      have Ὅ := (ρ (d u J l)).2
      exact c _ (is3Clique_triple_iff.mpr ⟨Ὠ, ((Ñ Q) w z).mp (E.symm ▸ mem_erase.mpr ⟨ὦ, Ὅ⟩), Ὤ⟩))
    have := card_le_card ὶ; rw [(Ò Q), card_singleton] at this; have := (μ J).2; omega
  have f : ∀ v : Fin 20, (Ï Q) v = 4 := fun v => by
    by_contra h; have : 0 < O.card := card_pos.mpr ⟨v, ν ⟨mem_univ _, by have := i v; omega⟩⟩; omega
  let ὣ : Fin 20 := ⟨0, by omega⟩
  have ᾒ : ∑ x : Fin 20, (Ï Q) x = 80 := by simp [f]
  have ᾂ : ∑ u ∈ (Î Q) ὣ, (Ï Q) u = 16 := by simp [f, (Ò Q)]
  have o := ὁ Q c ὣ
  exact Ἱ Q c C ὣ (f ὣ) (by omega) (by omega)
end Elem
end OMA_E151_H2

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 :=
  OMA_E151_H2.sol
