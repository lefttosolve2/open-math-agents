import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1

namespace Erdos107Direct

private abbrev Coloring := Fin 16 → Fin 16 → Fin 16 → Bool

private def Packet (h : Coloring) : Prop :=
  ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)

private def Witness (h : Coloring) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)

private inductive Omission where
  | first | second | third | fourth

private def select {α : Type} (o : Omission) (a b c d : α) : α × α × α :=
  match o with
  | .first => (b, c, d)
  | .second => (a, c, d)
  | .third => (a, b, d)
  | .fourth => (a, b, c)

set_option maxHeartbeats 0 in
private theorem forbidPacket (a b c d s : Bool) (o : Omission)
    (p : (a = b ∧ b = c) ∨ (a = b ∧ c = d) ∨ (b = c ∧ c = d)) :
    (select o a b c d).1 = s →
    (select o a b c d).2.1 = !s →
    (select o a b c d).2.2 = s → False := by
  cases o <;> cases s <;> cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [select]

private theorem forceColor (x s : Bool) (p : x = !s → False) : x = s := by
  cases x <;> cases s <;> simp_all

private abbrev Triple := Fin 16 × Fin 16 × Fin 16

private structure Lit where
  triple : Triple
  color : Bool
  deriving DecidableEq

private def lit (a b c : Fin 16) (s : Bool) : Lit := ⟨(a, b, c), s⟩

private def flip (l : Lit) : Lit := ⟨l.triple, !l.color⟩

private def Holds (h : Coloring) (l : Lit) : Prop :=
  h l.triple.1 l.triple.2.1 l.triple.2.2 = l.color

private theorem flip_of_not {h : Coloring} {l : Lit}
    (p : ¬ Holds h l) : Holds h (flip l) := by
  rcases l with ⟨t, s⟩
  cases s
  · exact forceColor _ true p
  · exact forceColor _ false p

-- A clause lists simultaneous assignments that lead to a contradiction.
private abbrev Blocked (h : Coloring) (c : List Lit) : Prop :=
  (∀ l ∈ c, Holds h l) → False

private abbrev Clause :=
  {c : List Lit // ∀ h : Coloring, Packet h → ¬ Witness h → Blocked h c}

private def packetRule (a b c d : Fin 16) (o : Omission) (s : Bool)
    (ord : a < b ∧ b < c ∧ c < d) : Clause := by
  let t := select o ((a, b, c) : Triple) (a, b, d) (a, c, d) (b, c, d)
  let x : Lit := ⟨t.1, s⟩
  let y : Lit := ⟨t.2.1, !s⟩
  let z : Lit := ⟨t.2.2, s⟩
  refine ⟨[x, y, z], ?_⟩
  intro h hp _ all
  have hx := all x (by simp)
  have hy := all y (by simp)
  have hz := all z (by simp)
  apply forbidPacket (h a b c) (h a b d) (h a c d) (h b c d) s o
    (hp a b c d ord.1 ord.2.1 ord.2.2)
  · cases o <;> exact hx
  · cases o <;> exact hy
  · cases o <;> exact hz

private def cupRule (a b c d e : Fin 16)
    (ord : a < b ∧ b < c ∧ c < d ∧ d < e) : Clause := by
  refine ⟨[lit a b c true, lit b c d true, lit c d e true], ?_⟩
  intro h _ no all
  rcases ord with ⟨ab, bc, cd, de⟩
  exact no (Or.inl ⟨a, b, c, d, e, ab, bc, cd, de,
    all (lit a b c true) (by simp), all (lit b c d true) (by simp),
    all (lit c d e true) (by simp)⟩)

private def capRule (a b c d e f : Fin 16)
    (ord : a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f) : Clause := by
  refine ⟨[lit a b c false, lit b c d false, lit c d e false, lit d e f false], ?_⟩
  intro h _ no all
  rcases ord with ⟨ab, bc, cd, de, ef⟩
  exact no (Or.inr (Or.inl ⟨a, b, c, d, e, f, ab, bc, cd, de, ef,
    all (lit a b c false) (by simp), all (lit b c d false) (by simp),
    all (lit c d e false) (by simp), all (lit d e f false) (by simp)⟩))

private def mixedFourRule (a x y b u v : Fin 16)
    (ord : a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b) : Clause := by
  refine ⟨[lit a x y true, lit x y b true, lit a u v false, lit u v b false], ?_⟩
  intro h _ no all
  rcases ord with ⟨ax, xy, yb, au, uv, vb⟩
  exact no (Or.inr (Or.inr (Or.inl ⟨a, b, x, y, u, v, ax, xy, yb, au, uv, vb,
    all (lit a x y true) (by simp), all (lit x y b true) (by simp),
    all (lit a u v false) (by simp), all (lit u v b false) (by simp)⟩)))

private def mixedFiveRule (a x b u v w : Fin 16)
    (ord : a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b) : Clause := by
  refine ⟨[lit a x b true, lit a u v false, lit u v w false, lit v w b false], ?_⟩
  intro h _ no all
  rcases ord with ⟨ax, xb, au, uv, vw, wb⟩
  exact no (Or.inr (Or.inr (Or.inr ⟨a, b, x, u, v, w, ax, xb, au, uv, vw, wb,
    all (lit a x b true) (by simp), all (lit a u v false) (by simp),
    all (lit u v w false) (by simp), all (lit v w b false) (by simp)⟩)))

private def vertex (n i : Nat) : Fin 16 :=
  ⟨n / (16 ^ i) % 16, Nat.mod_lt _ (by decide)⟩

private def omission : Nat → Omission
  | 0 => .first
  | 1 => .second
  | 2 => .third
  | _ => .fourth

-- Six hexadecimal digits store vertices. The next digit specifies the rule.
private def decodeClause (n : Nat) : Option Clause :=
  let a := vertex n 0
  let b := vertex n 1
  let c := vertex n 2
  let d := vertex n 3
  let e := vertex n 4
  let f := vertex n 5
  match n / 0x1000000 with
  | 8 =>
    if o : a < b ∧ b < c ∧ c < d ∧ d < e then
      some (cupRule a b c d e o)
    else none
  | 9 =>
    if o : a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f then
      some (capRule a b c d e f o)
    else none
  | 10 =>
    if o : a < b ∧ b < c ∧ c < d ∧ a < e ∧ e < f ∧ f < d then
      some (mixedFourRule a b c d e f o)
    else none
  | 11 =>
    if o : a < b ∧ b < c ∧ a < d ∧ d < e ∧ e < f ∧ f < c then
      some (mixedFiveRule a b c d e f o)
    else none
  | k =>
    if o : a < b ∧ b < c ∧ c < d then
      some (packetRule a b c d (omission (k / 2)) (k % 2 == 1) o)
    else none

private inductive Trie (α : Type) where
  | empty
  | node (values : List α) (lo hi : Trie α)

private def Trie.get {α : Type} : List Bool → Trie α → List α
  | [], .empty => []
  | [], .node xs _ _ => xs
  | _ :: _, .empty => []
  | false :: ks, .node _ lo _ => Trie.get ks lo
  | true :: ks, .node _ _ hi => Trie.get ks hi

private def Trie.put {α : Type} : List Bool → α → Trie α → Trie α
  | [], x, .empty => .node [x] .empty .empty
  | [], x, .node xs lo hi => .node (x :: xs) lo hi
  | false :: ks, x, .empty => .node [] (Trie.put ks x .empty) .empty
  | true :: ks, x, .empty => .node [] .empty (Trie.put ks x .empty)
  | false :: ks, x, .node xs lo hi => .node xs (Trie.put ks x lo) hi
  | true :: ks, x, .node xs lo hi => .node xs lo (Trie.put ks x hi)

private def Trie.Good {α : Type} (P : α → Prop) : Trie α → Prop
  | .empty => True
  | .node xs lo hi => (∀ x ∈ xs, P x) ∧ Trie.Good P lo ∧ Trie.Good P hi

private theorem Trie.get_ok {α : Type} {P : α → Prop} (k : List Bool)
    {t : Trie α} (ht : Trie.Good P t) {x : α} (hx : x ∈ Trie.get k t) : P x := by
  induction k generalizing t with
  | nil =>
    cases t with
    | empty => simp [Trie.get] at hx
    | node xs lo hi => exact ht.1 x hx
  | cons b k ih =>
    cases t with
    | empty => simp [Trie.get] at hx
    | node xs lo hi =>
      cases b
      · exact ih ht.2.1 hx
      · exact ih ht.2.2 hx

private theorem Trie.put_ok {α : Type} {P : α → Prop} (k : List Bool)
    {t : Trie α} (ht : Trie.Good P t) {x : α} (hx : P x) :
    Trie.Good P (Trie.put k x t) := by
  have cons_ok (xs : List α) (old : ∀ y ∈ xs, P y) : ∀ y ∈ x :: xs, P y := by
    intro y hy
    rcases List.mem_cons.mp hy with eq | mem
    · subst y
      exact hx
    · exact old y mem
  induction k generalizing t with
  | nil =>
    cases t with
    | empty => exact ⟨cons_ok [] (by simp), trivial, trivial⟩
    | node xs lo hi => exact ⟨cons_ok xs ht.1, ht.2.1, ht.2.2⟩
  | cons b k ih =>
    cases t with
    | empty =>
      have q := ih (t := Trie.empty) (by trivial)
      cases b
      · exact ⟨by simp, q, trivial⟩
      · exact ⟨by simp, trivial, q⟩
    | node xs lo hi =>
      cases b
      · exact ⟨ht.1, ih ht.2.1, ht.2.2⟩
      · exact ⟨ht.1, ht.2.1, ih ht.2.2⟩

private def bits : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, n => (n % 2 == 1) :: bits k (n / 2)

private def key (l : Lit) : List Bool :=
  l.color :: (bits 4 l.triple.1.val ++ bits 4 l.triple.2.1.val ++ bits 4 l.triple.2.2.val)

private abbrev State := Trie Lit

private def add (t : State) (l : Lit) : State := Trie.put (key l) l t

private theorem add_ok {h : Coloring} {t : State} {l : Lit}
    (ht : Trie.Good (Holds h) t) (hl : Holds h l) :
    Trie.Good (Holds h) (add t l) :=
  Trie.put_ok (key l) ht hl

private def seen (t : State) (l : Lit) : Bool :=
  decide (l ∈ Trie.get (key l) t)

private theorem seen_ok {h : Coloring} {t : State} {l : Lit}
    (ht : Trie.Good (Holds h) t) (hl : seen t l = true) : Holds h l :=
  Trie.get_ok (key l) ht (of_decide_eq_true hl)

private def missing (t : State) (c : List Lit) : List Lit :=
  c.filter (fun l => !seen t l)

private theorem missing_blocked {h : Coloring} {t : State} {c : List Lit}
    (ht : Trie.Good (Holds h) t) (hc : Blocked h c) : Blocked h (missing t c) := by
  intro all
  apply hc
  intro l hl
  by_cases hs : seen t l = true
  · exact seen_ok ht hs
  · apply all l
    change l ∈ c.filter (fun x => !seen t x)
    apply List.mem_filter.mpr
    exact ⟨hl, by cases e : seen t l <;> simp_all⟩

private theorem single_blocked {h : Coloring} {l : Lit}
    (hc : Blocked h [l]) : Holds h (flip l) := by
  apply flip_of_not
  intro hl
  apply hc
  intro x hx
  have eq : x = l := by simpa using hx
  subst x
  exact hl

private inductive Step where
  | clash
  | skip
  | push (l : Lit)

private def Step.Good (h : Coloring) : Step → Prop
  | .clash => False
  | .skip => True
  | .push l => Holds h l

private def inspect (t : State) (c : Clause) : Step :=
  match missing t c.val with
  | [] => .clash
  | [l] => if seen t (flip l) then .skip else .push (flip l)
  | _ => .skip

private theorem inspect_ok {h : Coloring} (hp : Packet h) (no : ¬ Witness h)
    {t : State} (ht : Trie.Good (Holds h) t) (c : Clause) :
    Step.Good h (inspect t c) := by
  have bad := missing_blocked ht (c.property h hp no)
  unfold inspect
  generalize missing t c.val = xs at bad ⊢
  cases xs with
  | nil => exact bad (by simp)
  | cons l ls =>
    cases ls with
    | nil =>
      by_cases hs : seen t (flip l) = true
      · simp [hs, Step.Good]
      · simpa [hs, Step.Good] using single_blocked bad
    | cons x xs => trivial

private def propagate (ix : Trie Clause) :
    Nat → State → List Clause → List Lit → Option State
  | 0, t, _, _ => some t
  | _ + 1, t, [], [] => some t
  | k + 1, t, [], l :: work => propagate ix k t (Trie.get (key l) ix) work
  | k + 1, t, c :: cs, work =>
    match inspect t c with
    | .clash => none
    | .skip => propagate ix k t cs work
    | .push l => propagate ix k (add t l) cs (l :: work)

private theorem propagate_ok {h : Coloring} (hp : Packet h) (no : ¬ Witness h)
    (ix : Trie Clause) (fuel : Nat) (t : State) (cs : List Clause) (work : List Lit)
    (ht : Trie.Good (Holds h) t) :
    ∃ t', propagate ix fuel t cs work = some t' ∧ Trie.Good (Holds h) t' := by
  induction fuel generalizing t cs work with
  | zero => exact ⟨t, rfl, ht⟩
  | succ k ih =>
    cases cs with
    | nil =>
      cases work with
      | nil => exact ⟨t, rfl, ht⟩
      | cons l work => exact ih t (Trie.get (key l) ix) work ht
    | cons c cs =>
      have good := inspect_ok hp no ht c
      cases eq : inspect t c with
      | clash =>
        rw [eq] at good
        exact False.elim good
      | skip =>
        simpa only [propagate, eq] using ih t cs work ht
      | push l =>
        rw [eq] at good
        simpa only [propagate, eq] using ih (add t l) cs (l :: work) (add_ok ht good)

private inductive SplitTree where
  | leaf
  | fork (l : Lit) (yes no : SplitTree)

private def verify (ix : Trie Clause) : SplitTree → State → List Lit → Bool
  | .leaf, t, work => (propagate ix 1024 t [] work).isNone
  | .fork l yes no, t, work =>
    match propagate ix 1024 t [] work with
    | none => true
    | some u =>
      verify ix yes (add u l) [l] && verify ix no (add u (flip l)) [flip l]

private theorem and_parts {a b : Bool} (p : (a && b) = true) :
    a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

private theorem verify_ok {h : Coloring} (hp : Packet h) (no : ¬ Witness h)
    (ix : Trie Clause) (tree : SplitTree) (t : State) (work : List Lit)
    (ht : Trie.Good (Holds h) t) (closed : verify ix tree t work = true) : False := by
  induction tree generalizing t work with
  | leaf =>
    obtain ⟨u, eq, _⟩ := propagate_ok hp no ix 1024 t [] work ht
    simpa [verify, eq] using closed
  | fork l yes neg ihYes ihNo =>
    obtain ⟨u, eq, hu⟩ := propagate_ok hp no ix 1024 t [] work ht
    have both :
        (verify ix yes (add u l) [l] &&
          verify ix neg (add u (flip l)) [flip l]) = true := by
      simpa only [verify, eq] using closed
    rcases and_parts both with ⟨hy, hn⟩
    by_cases hl : Holds h l
    · exact ihYes (add u l) [l] (add_ok hu hl) hy
    · exact ihNo (add u (flip l)) [flip l] (add_ok hu (flip_of_not hl)) hn

-- Each word has a leading sentinel and stores its low digits first.
private def unpack (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, x => if x ≤ 1 then [] else x % base :: unpack base k (x / base)

private def clauseWords : List Nat := [
  0x12007432200653220064322005432100b8431007653000fba9000dca9000ca96000ca87000c632,
  0x1200c975200c974200c652200c642200c632200c432200a652200a542200a53220095322007532,
  0x1300b753300b543300a87530075433007320200ed97200ed95200dc65200dc64200ca85200c987,
  0x140098764009763400976240097614006210300dc98300ba75300b875300b874300b873300b853,
  0x15003210400cb96400ca62400ca51400ca42400ca32400c974400c964400a964400a760400a621,
  0x1500ba965009753500974350095315008721500765350076435007421500632150053215004321,
  0x1600621060054326004210500dcb8500dcb7500dcb5500dcb4500dcb3500dc98500dc94500ca97,
  0x170073217007310600c987600c976600c975600b987600b976600a976600a96560098326008754,
  0x1700dca8700ca98700c642700a9437009754700975170096527009642700954370094317007543,
  0x180754208075321807521080743218074210807321080643218054321805421080532108043210,
  0x180852108084321808421080832108076543807652180765108076421807641080763218075421,
  0x180943218087543808752180875208087431808742180874208087321808721080854218085321,
  0x180a942180a932180a931080a875280a874280a872180a854380a852180a842180a63218095321,
  0x180a985380a984380a975480a975380a974380a972180a964380a954380a952180a943180a9430,
  0x180b742180b732180b543180b543080b542180b542080b532180b531080b432180b321080a9854,
  0x180b852180b851080b843180b843080b842180b841080b832180b831080b754380b752180b7520,
  0x180b875180b874380b874180b873180b873080b872180b871080b854380b854180b853180b8530,
  0x180ba53080b975380b975280b974280b972180b954380b954180b952180b942080b875480b8753,
  0x180ba85480ba85380ba85180ba84380ba84180ba83180ba82180ba75380ba74380ba54380ba541,
  0x180ba97480ba97380ba97180ba95480ba95380ba95180ba94380ba87580ba87480ba87380ba871,
  0x180da95380da94180da93180ca75480ca74380ba98580ba98480ba98380ba98280ba98180ba975,
  0x180dc98580dc98480dc98380dc97580dc97480dc94380dc87580dc87380dc85380dc84380dc621,
  0x180fba8480fba8380fba5480fba5380fba4380fa96280edb9780dca9880dca8580dca8480dca83,
  0x180fedb780fedb580fedb480fedb380feda880fed9880fed9480fdc9880fba9880fba8780fba85,
  0x19a654219a654209a653209a652109a643209a6421096543209654310965421080fedba80fedb8,
  0x19cb76439ca97649ca97619ca97609ca87649c987649c987639c987619c987609c972109a65432,
  0x19dba9639dba9619db96409db87649db87639db87619da52109cba8769cb96549cb96509cb8760,
  0x19ea64329ea64209ea62109e654329e654209e652109e642109e542109dba9769dba9659dba964,
  0x19eda9639eda9609ed98769ed97649ed97639ed97609ed97549ed94109ed75219ed52109ea6520,
  0x19edc6549edc6519edc6509edc6409edc6309edc6109edc5109edc4109eda9769eda9659eda964,
  0x19fdca619fdca609fdc6419edca639edca509edca419edca409edca309edca109edc8769edc742,
  0x19fe65329fe65209fe64329fe64219fe62109fe54209fe52109fe42109fdca769fdca659fdca64,
  0x1a319420a317650a317520a317420a315420a217650a217640a2175409fea4209fea2109fe6542,
  0x1a435210a429610a427651a427650a419320a417650a417520a417320a415320a327650a319520,
  0x1a519320a517640a517420a517320a439210a438752a437652a437610a437521a437520a437210,
  0x1a538210a537642a537621a537610a537421a537420a537210a536410a527641a527640a526410,
  0x1a719320a54a973a54a972a548321a547621a547321a53a972a539210a538742a538721a538421,
  0x1a759421a759321a749621a749521a749321a739521a739520a739421a739420a739210a719420,
  0x1a83a942a839752a839742a839721a839652a839642a839621a839542a839521a839421a759621,
  0x1a84ca72a84ca52a84a973a84a953a849753a849721a849652a849621a849521a849321a83a952,
  0x1a85ca64a85ca42a85a974a85a962a85a943a85a942a859743a859721a859643a859621a859421,
  0x1a87a954a87a943a879654a879653a879643a879621a879543a879521a879421a85ca74a85ca72,
  0x1a93ca62a93c642a93c621a87ca65a87ca64a87ca62a87ca54a87ca42a87a965a87a964a87a962,
  0x1aa9c754aa9c654aa8dc97aa8d754aa8c654aa8c652aa8c642a98c621a97c654a97c621a93ca72,
  0x1ab4d973ab4d953ab4ca73ab4ca53ab4c653ab3dc62ab3da92ab3d982ab3d972ab3d952ab3ca42,
  0x1ab5da93ab5d984ab5d974ab5d973ab5d943ab5ca74ab5ca64ab5ca43ab4dc93ab4da93ab4d983,
  0x1ab7da94ab7d953ab7d943ab7ca65ab7ca64ab7ca63ab7ca54ab5dc94ab5dc93ab5dc64ab5dc63,
  0x1ab8d543ab8ca75ab8ca54ab8c743ab8c654ab8c653ab8c643ab7dc95ab7dc94ab7dc65ab7dc54,
  0x1ab8dca7ab8dc97ab8dc95ab8dc94ab8dc75ab8dc74ab8d973ab8d953ab8d754ab8d753ab8d743,
  0x1b421620adcfea6adcfe65abafed9abafed7abafed5abafdc9abadc98abadc95abadc85abadc84,
  0x1b521760b521640b432a60b432760b432650b431760b431650b431520b421a60b421760b421650,
  0x1b542760b542630b542610b541760b532a60b532760b532640b531760b531640b521a60b521960,
  0x1b621a40b543c62b543a62b543962b543762b543652b543621b543610b542a61b542a60b542761,
  0x1b653a42b652a41b652a40b652a30b652a10b643a52b642a51b642a30b642a10b632a40b621a50,
  0x1b752a61b752a60b743c62b743a62b743962b742a61b742a60b732a60b721a60b721a40b654a32,
  0x1b853c62b853962b843c61b843962b754c62b754a62b754962b753c62b753a62b753962b752c61,
  0x1b952a61b943c62b942c61b876974b875964b875962b874963b874962b873962b854c61b854962,
  0x1b972ca1b972c61b972c51b972c41b972a61b963c62b954c62b954a60b953c62b952ca1b952c61,
  0x1b985c64b985c63b985c62b984c62b983c62b982c61b975c64b975c62b974c62b973c62b973c61,
  0x1ba84c62ba83c62ba75c64ba75c42ba74c62ba54c62b987dc6b987c65b987c64b987c63b987c62,
  0x1ba95c62ba94c62ba93c62ba92c61ba92c51ba92c41ba87d52ba87c65ba87c64ba85c64ba85c62,
  0x1bb75ca3bb75c63bb54ca3bb54c63bb54c62bb43c62ba97c65ba97c64ba97c61ba97c42ba95c64,
  0x1bb87dc6bb87ca6bb87c65bb87c63bb87c62bb87c54bb85c64bb85c63bb84c63bb83c62bb76c43,
  0x1bb97c62bb96fe5bb96da5bb96ca5bb96ca4bb96c65bb96c62bb96c54bb95c63bb95c62bb94c63,
  0x1bd75e42bd74e62bd74e52bd54e62bba9dc6bba9c65bba9c64bba9c63bba8c64bba7fe6bb97c64,
  0x1bd97e42bd95ea4bd95ea2bd95e64bd95e62bd95e42bd94ea2bd94e62bd94e52bd75e64bd75e62,
  0x1bdc6fe5bdc6fe4bdc6e54bda9e65bda9e64bd97ea6bd97e65bd97e64bd97e62bd97e54bd97e52,
  0x1bdcafe6bdcae65bdcae64bdc7fe6bdc7e65bdc7e64
]

private def clauseIndex : Trie Clause :=
  ((clauseWords.flatMap (unpack 0x10000000 32)).filterMap decodeClause).foldl
    (fun t c => c.val.foldl (fun u l => Trie.put (key l) c u) t) .empty

-- The tree is in postorder. Zero is a leaf, and a fork stores one plus its triple code.
private def treeWords : List Nat := [
  0x1000000000755000b88c66000533754000000000c66000baa000a98533ca7000000000000000,
  0x1caac98976000b88a98953000000000000522000000b88000976522000ca7000000000755baa,
  0x1000000000975b88000722000dcb422000976000ca7000000000000543622c66b88000000533,
  0x1000211000000000c65baa000000000c65b88000622baa000722000dcb000000000baac98422,
  0x1211dcb000000dcb000000543ca7dcb000000000a97baa211000000dcbc65000211000ca7000,
  0x1211000ca7000000211000000000b88baa000543000422833c65000000000000833755baa000,
  0x1754b86baa000422000211b84000000000422743211000dcb000000b88211000000643baa000,
  0x1000722211000c66000000655211baa000dcb000000000baa000643211dcb000000000000533,
  0x1000000743653655211522000b85000000000000211000000000000744baa000211000ca7000,
  0x1000b88baac66000744211000422b85000000000000643dcbc66000b85000211422000522000,
  0x1000000c65000422000c66000544000000b88c66000755eda854000000000000000433544754,
  0x1533522754000211544000c65000000544c66c65000000000000000000544000c65000854000,
  0x1c99433baa743544000543000855722833eda211000844000973000000000000000000422722
]

private def pushTree (stack : List SplitTree) (n : Nat) : List SplitTree :=
  match n, stack with
  | 0, _ => .leaf :: stack
  | k + 1, no :: yes :: rest =>
    .fork (lit (vertex k 0) (vertex k 1) (vertex k 2) true) yes no :: rest
  | _, _ => []

private def splitPlan : SplitTree :=
  match (treeWords.flatMap (unpack 0x1000 32)).foldl pushTree [] with
  | [tree] => tree
  | _ => .leaf

private def seeds : List Lit :=
  [lit 6 7 8 false, lit 7 8 9 false, lit 5 6 7 true, lit 8 9 10 true,
   lit 12 13 14 false, lit 6 9 11 false, lit 9 11 12 false, lit 11 13 14 true,
   lit 1 2 3 true, lit 13 14 15 true, lit 9 12 13 true, lit 2 6 12 true,
   lit 8 9 11 true, lit 11 12 13 true, lit 10 11 12 false]

private def start (xs : List Lit) : State :=
  xs.foldr (fun l t => add t l) .empty

private theorem start_ok {h : Coloring} (xs : List Lit)
    (all : ∀ l ∈ xs, Holds h l) : Trie.Good (Holds h) (start xs) := by
  induction xs with
  | nil => trivial
  | cons l ls ih =>
    exact add_ok (ih (fun k hk => all k (List.mem_cons_of_mem _ hk)))
      (all l (by simp))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem certificate_closes :
    verify clauseIndex splitPlan (start seeds) seeds = true := by
  decide +kernel

theorem prove :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1
  try dsimp only
  intro h hp h678 h789 h567 h8910 _r1 d121314 d6911 _r2 d91112 h111314 ends joins
  apply Classical.byContradiction
  intro no
  change Packet h at hp
  change ¬ Witness h at no
  have f121314 : h 12 13 14 = false := forceColor _ false d121314
  have f6911 : h 6 9 11 = false := forceColor _ false d6911
  have f91112 : h 9 11 12 = false := forceColor _ false d91112
  have left13 (i : Fin 16) (hi : i < 11) : h i 11 13 = false := by
    apply forceColor _ false
    intro t
    exact no (Or.inl ⟨i, 11, 13, 14, 15, hi, by decide, by decide, by decide,
      t, h111314, ends.2⟩)
  have t111213 : h 11 12 13 = true := by
    apply forceColor _ true
    intro f
    exact forbidPacket (h 9 11 12) (h 9 11 13) (h 9 12 13) (h 11 12 13)
      false .first (hp 9 11 12 13 (by decide) (by decide) (by decide))
      (left13 9 (by decide)) joins.1 f
  have left12 (i : Fin 16) (hi : i < 11) : h i 11 12 = false := by
    apply forceColor _ false
    intro t
    exact forbidPacket (h i 11 12) (h i 11 13) (h i 12 13) (h 11 12 13)
      true .third (hp i 11 12 13 hi (by decide) (by decide))
      t (left13 i hi) t111213
  have t8911 : h 8 9 11 = true := by
    apply forceColor _ true
    intro f
    exact no (Or.inr (Or.inl ⟨6, 7, 8, 9, 11, 12,
      by decide, by decide, by decide, by decide, by decide, h678, h789, f, f91112⟩))
  have f101112 := left12 10 (by decide)
  have h123 := ends.1
  have h131415 := ends.2
  have h91213 := joins.1
  have h2612 := joins.2
  have root : ∀ l ∈ seeds, Holds h l := by
    intro l hl
    simp only [seeds, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;>
      subst l <;> dsimp [Holds, lit] <;> assumption
  exact verify_ok hp no clauseIndex splitPlan (start seeds) seeds
    (start_ok seeds root) certificate_closes

end Erdos107Direct

theorem OMA.solution :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
  exact Erdos107Direct.prove
