import Solver
set_option maxHeartbeats 3000000
namespace Football
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n (k+1)*(n+1)/(n-k) + (if n = k then 1 else 0)

def pascal : Array Nat := Array.ofFn (fun i : Fin 800 => binom (i.val/16) (i.val%16))
@[inline] def choose (a b : Nat) := pascal[a*16+b]?.getD 0

def rankAux (l : Nat) : Score → Nat → Nat → Nat
  | [], _, s => s
  | x::xs, i, s => rankAux l xs (i-1) (s+choose (x.toNat-l+i-1) i)
def rank (m t l : Nat) (u v : Score) :=
  rankAux l u t (rankAux l v.reverse.tail (m-1) 0)

structure Cell (m : Nat) where
  u : Score
  v : Score
  z : Block (stage m u v)
abbrev Grid (m : Nat) := Array (Option (Cell m))
structure Table (m : Nat) where
  l : Nat
  data : Grid m

def getCell {m : Nat} (tab : Table m) (t : Nat) (u v : Score) : Vec (stage m u v) :=
  let i := rank m t tab.l u v
  match tab.data[i]?.join with
  | some c =>
    if h : c.u = u ∧ c.v = v then
      h.1 ▸ h.2 ▸ (⟨fun r => get c.z r⟩ : Vec (stage m c.u c.v))
    else limit m u v ⟨fun _ => miss _⟩
  | none => limit m u v ⟨fun _ => miss _⟩

structure Params where
  m : Nat
  t : Nat
  h : Nat
  b : Nat
  l : Nat
  u : Nat
  D : Nat
  R : Nat
  P : Nat
  N : Nat

def put {m : Nat} (p : Params) (src : Look m) (s id : Nat) (pre post : Score)
    (a : Grid m) : Grid m :=
  let top := min (3*(p.N-1)) (min ((post.headD 0).toNat+p.D)
    ((pre.headD (post.headD 0)).toNat+p.D+6))
  let j := m-p.t
  let lo := max (max (2*p.R-s) (p.N*p.b-3*p.P-s)) (p.u-6*p.t)
  let hi := min (min (6*j) (post.headD 0).toNat) (min
    ((pre.headD (post.headD 0)).toNat+6) (min (3*p.R-s) (p.N*top-2*p.P-s)))
  if lo > hi || s > 3*p.R || s+2*p.P > p.N*top then a else
  let u := pre.reverse
  let z := store m u post lo (hi+1-lo) (src u post)
  a.setIfInBounds id (some ⟨u,post,z⟩)

def fill {m : Nat} (p : Params) (src : Look m) (i s id hi : Nat)
    (pre post : Score) (a : Grid m) : Grid m :=
  match i with
  | 0 => put p src s id pre post a
  | i+1 => Id.run do
    let mut w := a
    let first := max (if i ≥ p.t then p.u else p.l) ((2*p.R-s-6)/(i+2))
    let last := if i < p.t then min hi (6*(m-1)) else hi
    for d in [first:last+1] do
      if s+d+i*p.l > 3*p.R then break
      let z := id + choose (d-p.l+i) (i+1)
      w := if i ≥ p.t then fill p src i (s+d) z d pre (d::post) w
           else fill p src i (s+d) z d (d::pre) post w
    return w

def single {m : Nat} (N h t : Nat) (src : Look m) : Table m :=
  let D := 6*(N-(m+1))
  let R := m*(m-1)+2*(m-t)
  let b := max h (2*(N-1))
  let l := b-D-6
  let u := b-D
  if h<u || h*(m+1)<2*R then ⟨l,#[]⟩ else
  let p : Params := ⟨m,t,h,b,l,u,D,R,N*(N-1)-R,N⟩
  let a := Array.replicate (choose (h-l+m-1) (m-1)) none
  ⟨l,fill p src (m-1) h 0 h [] [h] a⟩

def perH (n N h : Nat) (lower : Look n) : Table (n+1) := Id.run do
  let mut tab : Table (n+1) := ⟨0,#[]⟩
  for j in [1:n+2] do
    let t := n+1-j
    let prev : Look (n+1) := if j = 1 then
      fun u v => if h : v = [] then h.symm ▸ reset n lower u else ⟨fun _ => miss _⟩
      else getCell tab (t+1)
    let src : Look (n+1) := fun u v => match v with
      | [] => ⟨fun _ => miss _⟩
      | x::xs => next (n+1) prev u x xs
    tab := single N h t src
  return tab

def fromTables {m : Nat} (tabs : Array (Table m)) : Look m := fun u v =>
  let h := (v.getLastD 0).toNat
  match tabs[h]? with
  | some tab => getCell tab 0 u v
  | none => limit m u v ⟨fun _ => miss _⟩

structure Built (m : Nat) where
  get : Look m

def parallel {α : Type} (n : Nat) (f : Nat → α) : Array α :=
  let tasks := Array.ofFn (fun i : Fin n => Task.spawn fun _ => f (n-1-i.val))
  tasks.reverse.map Task.get

-- Partition by the largest two entries. The rank is only a search hint.
def piece {m : Nat} (p : Params) (g : Nat) (src : Look m) : Table m :=
  if g < p.l || g > p.h || (p.t < m-1 && g < p.u) ||
     (p.t = m-1 && g > 6*(m-1)) || p.h + m*g + 6 < 2*p.R then ⟨p.l,#[]⟩ else
  let a := Array.replicate (choose (g-p.l+m-2) (m-2)) none
  let pre := if p.t = m-1 then [(g:Int)] else []
  let post := if p.t = m-1 then [(p.h:Int)] else [(g:Int),(p.h:Int)]
  ⟨p.l,fill p src (m-2) (p.h+g) 0 g pre post a⟩

abbrev Split (m : Nat) := Array (Table m)
def readPiece {m : Nat} (tabs : Split m) (t : Nat) (u v : Score) :
    Vec (stage m u v) :=
  let v' := v.reverse.tail
  let g := (if t = m-1 then u.headD 0 else v'.headD 0).toNat
  match tabs[g]? with
  | none => limit m u v ⟨fun _ => miss _⟩
  | some tab =>
    let i := if t = m-1 then rankAux tab.l u.tail (m-2) 0
      else rankAux tab.l u t (rankAux tab.l v'.tail (m-2) 0)
    match tab.data[i]?.join with
    | some c =>
      if h : c.u = u ∧ c.v = v then
        h.1 ▸ h.2 ▸ (⟨fun r => get c.z r⟩ : Vec (stage m c.u c.v))
      else limit m u v ⟨fun _ => miss _⟩
    | none => limit m u v ⟨fun _ => miss _⟩

def job (n N h g : Nat) (lower : Look n) (initial : Split (n+1)) (start stop : Nat) :
    Table (n+1) := Id.run do
  let m := n+1
  let D := 6*(N-(m+1))
  let b := max h (2*(N-1))
  let l := b-D-6
  let u := b-D
  let mut tab : Table (n+1) := ⟨l,#[]⟩
  for j in [start:stop] do
    let R := m*(m-1)+2*j
    let t := m-j
    let p : Params := ⟨m,t,h,b,l,u,D,R,N*(N-1)-R,N⟩
    let prev : Look (n+1) := if j = 1 then
      fun u v => if h : v = [] then h.symm ▸ reset n lower u else ⟨fun _ => miss _⟩
      else if j = 2 then readPiece initial (t+1)
      else fun u v =>
        let i := rankAux l u (t+1) (rankAux l v.reverse.tail.tail (m-2) 0)
        match tab.data[i]?.join with
        | some c =>
          if h : c.u = u ∧ c.v = v then
            h.1 ▸ h.2 ▸ (⟨fun r => get c.z r⟩ : Vec (stage (n+1) c.u c.v))
          else limit (n+1) u v ⟨fun _ => miss _⟩
        | none => limit (n+1) u v ⟨fun _ => miss _⟩
    let src : Look (n+1) := fun u v => match v with
      | [] => ⟨fun _ => miss _⟩
      | x::xs => next (n+1) prev u x xs
    tab := piece p g src
  return tab

def perTop (n N h : Nat) (lower : Look n) : Split (n+1) :=
  let m := n+1
  let D := 6*(N-(m+1))
  if h+ D < 2*(N-1) || h < 2*m then #[] else
  let first := parallel (h+1) (fun g => job n N h g lower #[] 1 2)
  parallel (h+1) (fun g => job n N h g lower first 2 (m+1))

def level (n N : Nat) (lower : Look n) : Built (n+1) :=
  let sz := min (6*(n+1)) (3*(N-1))+1
  if n < 3 then
    let tabs := Array.ofFn (fun h : Fin sz => perH n N h.val lower)
    ⟨fromTables tabs⟩
  else
    let tabs := Array.ofFn (fun h : Fin sz => dbgTrace s!"level {n+2} max {h.val}" (fun _ => perTop n N h.val lower))
    ⟨fun u v =>
      let h := (v.getLastD 0).toNat
      match tabs[h]? with
      | some tab => readPiece tab 0 u v
      | none => limit (n+1) u v ⟨fun _ => miss _⟩⟩

def make (N : Nat) : (m : Nat) → Built m
  | 0 => ⟨base⟩
  | n+1 => level n N (make N n).get

def result (n : Nat) (look : Look n) (p : Int) :
    Cert (count legs (n+1) (List.replicate (n+1) p)) :=
  Cert.change (by rw [grouped,List.replicate_succ,count];rfl)
    (look [] (List.replicate n p) p)

def values (n : Nat) (look : Look n) : List Nat :=
  (List.range (n+1)).map fun (i : Nat) => (result n look (2*(n:Int)+i)).num
end Football

namespace Football
def validSum (xs : List Nat) : Nat :=
  if xs.contains 0 then 0 else (xs.map Nat.pred).sum + 1

def score (n : Nat) (b : Built n) := validSum (values n b.get)

def both (m : Nat) :=
  let a := make (m+2) m
  let first := score m a
  let b := level m (m+2) a.get
  (first,score (m+1) b)
end Football
