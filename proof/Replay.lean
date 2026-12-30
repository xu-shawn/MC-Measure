import MeasureProof

/-! # The model and the C code with the same numbers

Reads what trace.c recorded (see there for the lines) and does the same with the functions of the model. Every difference is
an error. The numbers are the same to the last bit, `single` and `one` round like the processor does.

The cells that trace.c picks are also a test of what the proofs assume about the ranges. check.c does that for many more. -/

open MeasureProof

/-- a line of words, and how many were read -/
structure Words where
  words : Array String
  at_ : Nat := 0

abbrev Read := StateM Words

def word : Read String := modifyGet fun w => (w.words.getD w.at_ "", { w with at_ := w.at_ + 1 })
def nat : Read Nat := return (← word).toNat!
def int : Read Int := return (← word).toInt!
def flag : Read Bool := return (← nat) != 0
def hex : Read Nat := return (← word).foldl (init := 0) fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toNat - 87)
def many {α : Type} (n : Nat) (r : Read α) : Read (Array α) := (Array.range n).mapM fun _ => r

/-- a float from its bits -/
def float : Read Rat := do
  let b ← hex
  let e := b / 2 ^ 23 % 256
  let m := b % 2 ^ 23 + (if e = 0 then 0 else 2 ^ 23)
  let e := max e 1
  let x : Rat := if e ≥ 150 then ((m * 2 ^ (e - 150) : Nat) : Rat) else mkRat m (2 ^ (150 - e))
  return if b ≥ 2 ^ 31 then -x else x

def span' : Read Span := return ⟨← float, ← float⟩
def spans' (n : Nat) : Read (Nat → Span) := do let x ← many n span'; return fun a => x.getD a ⟨0, 0⟩

/-- the number of a combination of bands, like in C -/
def number (ne : Nat → Nat) (ax q : List Nat) : Nat := (ax.zip q).foldl (fun i (a, j) => i * (ne a + 1) + j) 0

/-- the plan that C has, and whether it is the one of the model -/
def readPlan : Read (Nat × Target × List String) := do
  let biome ← nat
  let who ← nat
  let bridge ← flag
  let ax := (← many (← nat) nat).toList
  let e ← many 5 (do many (← nat) float)
  let rows ← many (← nat) hex
  let ne := fun a => (e.getD a #[]).size
  let sizes := (List.range ax.length).map fun k => (ax.take (k + 1)).foldl (fun n a => n * (ne a + 1)) 1
  let known ← sizes.toArray.mapM fun n => many n nat
  let plan : Plan := {
    ax, e := fun a => (e.getD a #[]).toList
    known := fun q => (known.getD (q.length - 1) #[]).getD (number ne ax q) 0
    row := fun q k => byte (rows.getD (number ne ax q) 0) k }
  let leaf := caves.findIdx? (·.biome == biome)
  let t : Target := { plan, biome, leaf, depth := true }
  let mut bad := []
  if t.who ≠ who then bad := "leaf" :: bad
  if t.bridge ≠ bridge then bad := "bridge" :: bad
  if leaf.isNone then
    let edges := (Array.range 5).map (kept biome)
    let p := planOf single biome ax (edges.getD · [])
    unless ax.Nodup && [T, H, E, W].all (fun a => ax.contains a == !(edges.getD a []).isEmpty) && !ax.contains C do bad := "order" :: bad
    unless (List.range 5).all fun a => p.e a == plan.e a do bad := "edges" :: bad
    unless (exts ne ax).all fun q => (List.range (ne C + 1)).all fun k => p.row q k == plan.row q k do bad := "row" :: bad
    unless (List.range ax.length).all fun k => (exts ne (ax.take (k + 1))).all fun q => p.known q == plan.known q do bad := "known" :: bad
  return (biome, t, bad)

/-- what `closest` and `climateToBiome` give -/
def readClosest : Read (List String) := do
  let v ← many 6 int
  let np : NP := fun i => v.getD i 0
  let a ← nat; let b ← nat; let c ← nat
  return (if closestBiome np true = a then [] else ["closest"]) ++ (if climateToBiome np = b then [] else ["climateToBiome"]) ++
    (if closestBiome np false = c then [] else ["closest without depth"])

def readContest : Read (List String) := do
  let who ← nat; let against ← nat
  let x ← spans' 6
  let win ← flag; let lose ← flag; let more ← nat
  let o := contest single x who against.testBit
  return (if o.win = win then [] else ["win"]) ++ (if o.lose = lose then [] else ["lose"]) ++
    (if (List.range biomes).all fun j => o.more j == more.testBit j then [] else ["more"])

def readSettle (t : Target) : Read (List String) := do
  let n ← nat
  let p := t.plan
  let l ← many n (do let q ← many p.ax.length nat; let s ← nat; return (q.toList, s, ← span'))
  let after ← many n nat
  let x := l.map (·.2.2)
  return if settle n p (l.map (·.1)) (fun k => x.getD k ⟨0, 0⟩) (l.map (·.2.1)) == after then [] else ["state"]

def readDig (t : Target) : Read (List String) := do
  let v : Rivals := ⟨(← nat).testBit, (← nat).testBit⟩
  let s ← nat; let wait ← flag
  let x ← spans' 6
  let s' ← nat; let wait' ← flag
  let y := dig single t v x (s, wait)
  return (if y.1 = s' then [] else ["state"]) ++ (if y.2 = wait' then [] else ["wait"])

structure LaneIn where
  cell : Cell
  state : Nat
  exact : Nat
  np : Array Int
  value : Array Rat
  rough : Array Span
  coarse : Array Span
  val : Array Rat
  all : Array Span
  steps : Array Span
  stages : Array (Array Span)

def readLane (nsteps nstages : Nat) : Read LaneIn := do
  let cell := (← nat, ← nat)
  let state ← nat; let exact ← nat
  let np ← many 6 int
  let a ← many 5 (do let v ← float; let r ← span'; let c ← span'; let x ← float; return (v, r, c, x, ← span'))
  return { cell, state, exact, np, value := a.map (·.1), rough := a.map (·.2.1), coarse := a.map (·.2.2.1), val := a.map (·.2.2.2.1), all := a.map (·.2.2.2.2)
           steps := ← many nsteps span', stages := ← many nstages (many 6 span') }

instance : Inhabited Span := ⟨⟨0, 0⟩⟩
instance : Inhabited LaneIn := ⟨⟨(0, 0), 0, 0, #[], #[], #[], #[], #[], #[], #[], #[]⟩⟩

/-- a vector of a tile: what `begin` says about its block, and the states of its cells -/
def readCells (t : Target) (fine : Array Bool) : Read (List String) := do
  let n ← nat; let b ← nat
  let opn ← flag; let deep ← flag; let rivals ← nat
  let x ← many 6 span'
  let nstages ← nat; let nsteps ← nat
  let ls ← many n (readLane nsteps nstages)
  let of := fun (c : Cell) => ls[c.1 % n]!
  let r : Views := {
    block := fun a _ => x[a]!, rough := fun a c => (of c).rough[a]!, coarse := fun a c => (of c).coarse[a]!
    fine := fun a => fine[a]!, value := fun a c => (of c).val[a]!, all := fun a c => (of c).all[a]!
    steps := (List.range nsteps).map fun m c => (of c).steps[m]!
    stage := fun m a c => ((of c).stages.getD m #[]).getD a ⟨0, 0⟩
    blockDepth := fun _ => x[5]!, stageDepth := fun m c => ((of c).stages.getD m #[]).getD 5 ⟨0, 0⟩ }
  let v := fun a c => (of c).value[a]!
  let g := beginBlock single t r b
  let mut bad := []
  if g.opn ≠ opn then bad := "open" :: bad
  if g.deep ≠ deep then bad := "deep" :: bad
  if deep && !(List.range biomes).all fun j => g.rivals.here j == rivals.testBit j && g.rivals.bank j == rivals.testBit (8 + j) then bad := "rivals" :: bad
  let c := vector n ls[0]!.cell.1 ls[0]!.cell.2
  for k in List.range n do
    let l := ls[k]!
    if c k ≠ l.cell || (c k).block ≠ b then bad := "place" :: bad
    let s := cellAt single n t r v b c k
    if s ≠ l.state then bad := s!"cell {l.cell}: {s} instead of {l.state}" :: bad
    let np := npOf (fun a => v a l.cell) (l.np[4]!)
    unless (List.range 6).all fun a => np a == l.np[a]! do bad := "np" :: bad
    if askExact t np ≠ l.exact then bad := "exact" :: bad
    -- what the proofs assume: `Views.Sound`, `Values` and `NoCaves`
    let has := fun (s : Span) a => decide (s.lo ≤ v a l.cell ∧ v a l.cell ≤ s.hi)
    let deep := fun (s : Span) => decide (trunc s.lo ≤ l.np[4]! ∧ l.np[4]! ≤ trunc s.hi)
    unless (List.range 5).all fun a => has x[a]! a && has l.rough[a]! a && has l.coarse[a]! a && has l.all[a]! a &&
        (l.all[a]!.lo ≤ l.val[a]! && l.all[a]!.hi ≥ l.val[a]!) && l.stages.all fun x => has x[a]! a do bad := "range" :: bad
    unless l.steps.all (has · C) do bad := "range in settle" :: bad
    unless deep x[5]! && l.stages.all fun x => deep x[5]! do bad := "depth" :: bad
    unless (List.range 6).all fun a => (np a).natAbs < 1000000 do bad := "values" :: bad
    unless t.depth || (np 4 ≤ -2 && (np 5).natAbs ≤ 32000 && ((np 5).natAbs ≤ 12500 || np 4 ≤ -10000)) do bad := "caves in the air" :: bad
    -- the climate values that `cell_depths` leaves out
    unless l.stages.all fun x => (List.range 5).all fun a => needs t g.rivals a || (x[a]!.lo == -FAR && x[a]!.hi == FAR) do bad := "need" :: bad
  return bad

/-- `tile_blocks`, call by call -/
def readTile : Read (List String) := do
  let slow := BitVec.ofNat 64 (← hex)
  let rows ← many 64 (many 4 hex)
  let take := fun k => Rows.make fun j => BitVec.ofNat 64 (rows[j]!)[k]!
  let (cnt, pas) := (take 0, take 1)
  let mut count := take 2
  let mut pass := take 3
  let mut begun : Row := 0
  let mut bad := []
  for _ in List.range (← nat) do
    let want := BitVec.ofNat 64 (← hex)
    let out := BitVec.ofNat 64 (← hex)
    -- the same as in `tileAsker`, with the slow blocks and the cells from C
    let new := newBlocks want begun
    begun := begun ||| new
    let mine := new &&& ~~~(slow &&& begun) ||| want &&& (slow &&& begun)
    if mine ≠ out then bad := "blocks" :: bad
    count := write mine count cnt.bit
    pass := write mine pass pas.bit
  let after ← many 64 (many 2 hex)
  unless (List.range 64).all fun j => count.row j == BitVec.ofNat 64 (after[j]!)[0]! && pass.row j == BitVec.ofNat 64 (after[j]!)[1]! do bad := "rows" :: bad
  return bad

/-- a made-up tile: its slow blocks, `pass` and `count` -/
structure Made where
  slow : Row := 0
  pass : Rows := Rows.zero
  count : Rows := Rows.zero

/-- what `made_up_start` and `made_up_blocks` do -/
def madeAsker (m : Made) : Asker where
  σ := Row
  start := 0
  ask := fun begun want count pass =>
    let new := newBlocks want begun
    let begun := begun ||| new
    let mine := new &&& ~~~m.slow ||| want &&& m.slow &&& begun
    (mine, write mine count m.count.bit, write mine pass m.pass.bit, begun)

def sum (x : Rows) : Row := (List.range 64).foldl (fun h j => (h ^^^ x.row j) * 0x9e3779b97f4a7c15 + (h >>> 32)) 0

/-- a patch with a tree of its tiles, the function in `Patch` gets slow. Only the tiles that `finish` can change are new -/
def Patch.settled (p : Patch) (at_ : List (Int × Int)) (old : Int → Int → Option TileS) : Patch :=
  let new := (at_.map fun (x, z) => ((x, z), p.tiles x z)).toArray
  { p with tiles := fun x z => match new.find? (·.1 == (x, z)) with | some t => t.2 | none => old x z }

/-- a whole measurement with one worker: the steps `take` and `finish` of `Step`, in the order in which C did them -/
def readFill : Read (List String) := do
  let x ← int; let z ← int; let r ← nat
  let side := 2 * r + 1
  let row := return BitVec.ofNat 64 (← hex)
  let made ← many (side * side) (do
    let slow ← row
    let l ← many 64 (do let a ← row; return (a, ← row))
    return ({ slow, pass := Rows.make fun j => (l.getD j (0, 0)).1, count := Rows.make fun j => (l.getD j (0, 0)).2 } : Made))
  let asker := fun (tx tz : Int) =>
    madeAsker (if tx.natAbs ≤ r ∧ tz.natAbs ≤ r then made.getD ((tz + r).toNat * side + (tx + r).toNat) {} else {})
  let mut p := startPatch x z
  let mut steps := 0
  repeat
    match p.jobs with
    | [] => return s!"no job in step {steps}" :: []
    | j :: _ =>
      let t := p.tileAt j.tx j.tz
      let some f := fillLoop (asker j.tx j.tz) t.vis (fromRows j.inn j.seed) t.known t.count t.pass0 Rows.zero none | return ["no end"]
      let old := p.tiles
      p := Patch.settled (finish p j [] f) [(j.tx, j.tz), (j.tx, j.tz - 1), (j.tx, j.tz + 1), (j.tx - 1, j.tz), (j.tx + 1, j.tz)] old
      steps := steps + 1
      let t := p.tileAt j.tx j.tz
      let mine : List Int := [j.tx, j.tz, p.count, p.queue.length]
      let c ← many 4 int
      let bits := [t.known, sum t.vis, sum t.count, sum t.pass, t.inn 0, t.inn 1, t.inn 2, t.inn 3]
      let d ← many 8 row
      if mine ≠ c.toList || bits ≠ d.toList then return [s!"step {steps}: {mine} {bits} instead of {c} {d}"]
    match p.queue with
    | [] => return if (← flag) then [] else ["not done"]
    | (tx, tz) :: q =>
      let old := p.tiles
      p := Patch.settled { p.put tx tz { p.tileAt tx tz with inn := fun _ => 0, queued := false, running := true } with
        queue := q, jobs := ⟨tx, tz, (p.tileAt tx tz).inn, none⟩ :: p.jobs } [(tx, tz)] old
  return []

/-! ## The numbers behind the ranges, with the operations of IEEE 754 (`one`) -/

instance : BEq (Id Rat) := inferInstanceAs (BEq Rat)
instance : BEq (Id Bool) := inferInstanceAs (BEq Bool)

/-- a double from its bits -/
def double : Read Rat := do
  let b ← hex
  let e := b / 2 ^ 52 % 2048
  let m := b % 2 ^ 52 + (if e = 0 then 0 else 2 ^ 52)
  let e := max e 1
  let x : Rat := if e ≥ 1075 then ((m * 2 ^ (e - 1075) : Nat) : Rat) else mkRat m (2 ^ (1075 - e))
  return if b ≥ 2 ^ 63 then -x else x

def readNoise : Read Perlin := do
  let a ← double; let b ← double; let c ← double
  let d := (← word).toList.toArray.map fun c => if c.isDigit then c.toNat - 48 else c.toNat - 87
  return { d := fun i => d.getD (2 * i) 0 * 16 + d.getD (2 * i + 1) 0, a, b, c }

def one_ {α : Type} (n : Nat) (f : Nat → α) : Array α := (Array.range n).map f
def two_ {α : Type} (n : Nat) (f : Nat → Nat → α) : Array (Array α) := (Array.range 5).map fun a => one_ n (f a)
/-- constants from arrays with them -/
def fromArrays (ns : Nat) (shift : Array Pitch) (oct : Array (Array Pitch)) (rest : Array (Array Rat)) (near slack0 slack1 : Array Rat) (n h coarse «end» : Array Nat) : Consts :=
  { ns, shift := fun i => shift.getD i ⟨0, 0, 0, 0, 0⟩, oct := fun a i => (oct.getD a #[]).getD i ⟨0, 0, 0, 0, 0⟩, rest := fun a i => (rest.getD a #[]).getD i 0
    near := (near.getD · 0), slack0 := (slack0.getD · 0), slack1 := (slack1.getD · 0), n := (n.getD · 0), h := (h.getD · 0), coarse := (coarse.getD · 0), «end» := («end».getD · 0) }
/-- the same numbers, each of them calculated only once -/
def Consts.kept (k : Consts) : Consts :=
  fromArrays k.ns (one_ k.ns k.shift) (two_ 9 k.oct) (two_ 19 k.rest) (one_ 5 k.near) (one_ 5 k.slack0) (one_ 5 k.slack1) (one_ 5 k.n) (one_ 5 k.h) (one_ 5 k.coarse) (one_ 5 k.end)

/-- `Perlin.Ok` -/
def Perlin.right (p : Perlin) : Bool := p.d 256 == p.d 0 && [p.a, p.b, p.c].all fun x => decide (0 ≤ x) && decide (x ≤ 256)

def readWorld : Read (World × List String) := do
  let k := Consts.kept (consts (← nat))
  let shift ← many (2 * k.ns) readNoise
  let oct ← (Array.range 5).mapM fun a => many (2 * k.n a) readNoise
  return ({ k, shift := fun i => shift.getD i ⟨fun _ => 0, 0, 0, 0⟩, oct := fun a i => (oct.getD a #[]).getD i ⟨fun _ => 0, 0, 0, 0⟩ },
    if shift.all Perlin.right && oct.all (·.all Perlin.right) then [] else ["noise"])

/-- `sampleClimate264` for a cell -/
def readCell (w : World) : Read (List String) := do
  let x ← int; let y ← int; let z ← int
  let v ← many 5 float
  let np ← many 6 int
  let g := w.climate y
  let mine := g.np x z
  return (if (List.range 5).all fun a => g.value a x z == v[a]! then [] else ["value"]) ++ (if (List.range 6).all fun a => mine a == np[a]! then [] else ["np"])

/-- `target_init` -/
def readHeight : Read (List String) := do
  let y ← int
  let d ← float
  let may ← flag
  return (if depth0 one y == d then [] else ["d0"]) ++ (if mayCave one d == may then [] else ["depth"])

/- The compiler makes a function with more arguments out of one that gives a function, and then it calculates everything again for each number of the result. It can't do that
if it doesn't know the monad. -/
section
variable {m : Type → Type} [Monad m] (A : Arith m)
@[noinline, nospecialize] def shiftOf (w : World) (tx tz : Int) (i j : Nat) : m (Rat × Rat) := do return (← w.suBy A tx tz i j, ← w.svBy A tx tz i j)
@[noinline, nospecialize] def fitOf (w : World) (a : Nat) (tx tz : Int) (bx bz : Nat) : m (Piece × Piece) := w.fitAxis A a tx tz bx bz
@[noinline, nospecialize] def octaveOf (amp f : Rat) (p : Perlin) (startx startz : Rat) (bx bz : Nat) (lou lov tu tv : Rat) : m Rat := octaveAt A amp f p startx startz bx bz lou lov tu tv
end

/-- a block: its place, and `tu` and `tv` of its cells -/
structure BlockIn where
  tx : Int
  tz : Int
  b : Nat
  tu : Cell → Rat
  tv : Cell → Rat

def readBlock (w : World) : Read (BlockIn × List String) := do
  let tx ← int; let tz ← int; let b ← nat
  let t ← many 64 (do return (← float, ← float))
  let at_ := fun (n : Nat) => ((b % 8 * 8 + n % 8, b / 8 * 8 + n / 8) : Cell)
  let find := fun (c : Cell) => t.getD (c.2 % 8 * 8 + c.1 % 8) (0, 0)
  let same := (List.range 64).all fun n =>
    let (i, j) := at_ n
    let (su, sv) := shiftOf one w tx tz i j
    inBlock one (i % 8) su == (find (i, j)).1 && inBlock one (j % 8) sv == (find (i, j)).2
  return (⟨tx, tz, b, fun c => (find c).1, fun c => (find c).2⟩, if same then [] else ["place"])

def numbers5 (l : Array Rat) : Nat → Nat → Rat := fun l' k => l.getD (l' * 5 + k) 0
def sameCo (c : Nat → Nat → Rat) (l : Array Rat) : Bool := (List.range 5).all fun l' => (List.range 5).all fun k => c l' k == numbers5 l l' k

/-- `fit_axis` and `find_range` for a block -/
def readFit (w : World) (t : BlockIn) : Read (List String) := do
  let a ← nat
  let c0 ← many 25 float; let e0 ← float
  let c1 ← many 25 float; let e1 ← float
  let ru ← float; let rv ← float
  let s ← span'
  let (p, q) := fitOf one w a t.tx t.tz (t.b % 8) (t.b / 8)
  let mine := blockRange one (q.within ru rv) ru rv
  return (if sameCo p.c c0 && sameCo q.c c1 then [] else ["co"]) ++ (if p.e == e0 && q.e == e1 then [] else ["err"]) ++
    (if ru == blockMost t.tu t.b && rv == blockMost t.tv t.b then [] else ["ru"]) ++ (if mine.lo == s.lo && mine.hi == s.hi then [] else ["range"])

/-- `add_octaves` for some cells of a block, the octaves from `mid` to `to` and then those from `from` to `mid` -/
def readOctaves (w : World) (t : BlockIn) : Read (List String) := do
  let a ← nat; let frm ← nat; let mid ← nat; let to ← nat
  let l ← many (← nat) (do return (← nat, ← float))
  let cell := fun (n : Nat) => ((t.b % 8 * 8 + n % 8, t.b / 8 * 8 + n / 8) : Cell)
  let least := fun (f : Cell → Rat) => l.foldl (fun m (n, _) => if f (cell n) < m then f (cell n) else m) FAR
  let lou := least t.tu; let lov := least t.tv
  let order := (octaves frm mid).reverse ++ (octaves mid to).reverse
  return if l.all fun (n, v) => sumOver one (fun o => octaveOf one (amp (w.k.oct a) o) (freq (w.k.oct a) o) (w.oct a o) (tile0 t.tx) (tile0 t.tz) (t.b % 8) (t.b / 8) lou lov
      (t.tu (cell n)) (t.tv (cell n))) order == v then [] else ["octaves"]

/-- the range of a cell -/
def readRange (k : Consts) : Read (List String) := do
  let how ← nat; let a ← nat; let q ← nat
  let c ← many 25 float
  let p : Piece := ⟨numbers5 c, ← float⟩
  let tu ← float; let tv ← float; let v ← float
  let s ← span'
  let r0 := k.rest a (k.end a); let r1 := k.rest a q
  let mine : Span := match how with
    | 0 => polyRange one p tu tv
    | 1 => stepRange one p r0 r1 tu tv v
    | 2 => finerRange one p r0 r1 tu tv v
    | 3 => coarseRange one p tu tv v
    | _ => bothSides one v (k.near a)
  return if mine.lo == s.lo && mine.hi == s.hi then [] else [s!"range {how}"]

/-- `find_depth` for a vector -/
def readDepth : Read (List String) := do
  let y ← int
  let d0 ← float
  let n ← nat
  let x ← many n (many 3 span')
  let s ← many n span'
  let mine := findDepth one d0 n fun k a => if a < C then ⟨0, 0⟩ else (x[k]!)[a - C]!
  return (if depth0 one y == d0 then [] else ["d0"]) ++ (if mine.length = n && (List.range n).all fun k => (mine.getD k ⟨0, 0⟩).lo == s[k]!.lo && (mine.getD k ⟨0, 0⟩).hi == s[k]!.hi then [] else ["depth"])

def main : IO UInt32 := do
  let input ← IO.getStdin
  let mut plans : Array (Option Target) := Array.replicate 256 none
  let mut target : Option (Target × Array Bool) := none
  let mut world : Option World := none
  let mut block : Option BlockIn := none
  let mut constants := consts 0
  let mut seen : List (String × Nat) := []
  let mut bad := 0
  repeat
    let l ← input.getLine
    if l.isEmpty then break
    let words := (l.trimAsciiEnd.toString.splitOn " ").toArray
    let kind := words.getD 0 ""
    let run {α : Type} (r : Read α) : α := (r.run ⟨words, 1⟩).1
    let mut errors := []
    match kind with
    | "plan" =>
      let (b, t, e) := run readPlan
      plans := plans.setIfInBounds b (some t)
      errors := e
    | "closest" => errors := run readClosest
    | "contest" => errors := run readContest
    | "settle" | "dig" =>
      let b := (words.getD 1 "").toNat!
      match plans.getD b none with
      | some t => errors := ((if kind == "dig" then readDig t else readSettle t).run ⟨words, 2⟩).1
      | none => errors := ["no plan"]
    | "target" =>
      let (b, d, fine) := run (do return (← nat, ← flag, ← many 5 flag))
      match plans.getD b none with
      | some t => target := some ({ t with depth := d }, fine)
      | none => errors := ["no plan"]
    | "cells" => match target with
      | some (t, fine) => errors := run (readCells t fine)
      | none => errors := ["no target"]
    | "tile" => errors := run readTile
    | "world" =>
      let (w, e) := run readWorld
      world := some w
      errors := e
    | "constants" => constants := Consts.kept (consts (run nat))
    | "height" => errors := run readHeight
    | "depth" => errors := run readDepth
    | "range" => errors := run (readRange constants)
    | "cell" | "block" | "fit" | "octaves" => match world, block with
      | none, _ => errors := ["no world"]
      | some w, b =>
        if kind == "cell" then errors := run (readCell w)
        else if kind == "block" then
          let (b, e) := run (readBlock w)
          block := some b
          errors := e
        else match b with
          | some b => errors := run (if kind == "fit" then readFit w b else readOctaves w b)
          | none => errors := ["no block"]
    | "fill" => errors := run readFill
    | _ => errors := ["what is this"]
    seen := match seen.lookup kind with
      | some n => seen.map fun (k, m) => if k == kind then (k, n + 1) else (k, m)
      | none => seen ++ [(kind, 1)]
    unless errors.isEmpty do
      bad := bad + 1
      if bad ≤ 20 then IO.println s!"{kind} {seen.lookup kind}: {errors.reverse}"
  IO.println (", ".intercalate (seen.map fun (k, n) => s!"{n} {k}") ++ s!": {bad} different")
  return if bad = 0 && !seen.isEmpty then 0 else 1
