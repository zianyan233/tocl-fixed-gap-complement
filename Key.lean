import Std
set_option autoImplicit false
set_option maxHeartbeats 1000000
/- Complementing a single fixed-gap pattern. Yuanhongde Wang.
   See paper/main.tex. All word intervals are half-open. -/
namespace Gap
abbrev A := Fin 4
abbrev W := List A
abbrev Lang := W → Prop
abbrev Tape := Nat → A
def Safe (m : Nat) (w : W) := ∀ i, w[i]? = some 1 → w[i+m]? ≠ some 1
def seg (t : Tape) (i j : Nat) : W := (List.range' i (j-i)).map t
variable {i j z m n a b : Nat} {t : Tape}
@[simp] theorem lenSeg : (seg t i j).length = j-i := by simp [seg]
@[simp] theorem segNil : seg t i i = [] := by simp [seg]
theorem glue (h : i ≤ j) (g : j ≤ z) : seg t i j ++ seg t j z = seg t i z := by
  unfold seg
  rw [← List.map_append]
  have e := List.range'_append_1 (s:=i) (m:=j-i) (n:=z-j)
  rw [show i+(j-i)=j by omega, show j-i+(z-j)=z-i by omega] at e
  rw [e]
theorem see (h : i+z < j) : (seg t i j)[z]? = some (t (i+z)) := by
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp [seg]

inductive R where
 | void | eps | lit (x : A)
 | alt (x y : R) | cat (x y : R) | star (x : R)
open R
def size : R → Nat
 | void | eps | lit _ => 1
 | alt x y | cat x y => size x + size y + 1
 | star x => size x + 1
def prod (P Q : Lang) : Lang := fun w => ∃ u v, P u ∧ Q v ∧ w = u ++ v
inductive Rep (P : Lang) : Lang
 | nil : Rep P []
 | snoc {u v} : Rep P u → P v → Rep P (u++v)
def L : R → Lang
 | void => fun _ => False
 | eps => fun w => w = []
 | lit x => fun w => w = [x]
 | alt x y => fun w => L x w ∨ L y w
 | cat x y => prod (L x) (L y)
 | star x => Rep (L x)

-- A check is a splice-closed interface on the active part of the tape.
def Port (m N : Nat) (t : Tape) (P : Lang) (i : Nat) :=
  P (seg t 0 i) ∧ ∀ u, P u → Safe m (u ++ seg t i N)
abbrev Check := Lang → Nat → Prop
inductive Tree where
 | tip (x : Option A)
 | fork (p q r s : Lang) (u v : Tree)
open Tree
def wt : Tree → Nat
 | tip none => 0
 | tip (some _) => 1
 | fork _ _ _ _ u v => wt u + wt v

-- Relaxation: all trees may be traversed any number of times.
inductive Walk (t : Tape) (C : Check) (a b : Nat) : Tree → Nat → Nat → Prop
 | skip {T i j} : (∀ x, a ≤ x → x < b → i ≤ x → x < j → False) → Walk t C a b T i j
 | tick {x i} : t i = x → Walk t C a b (tip (some x)) i (i+1)
 | join {T i j z} : Walk t C a b T i j → Walk t C a b T j z → Walk t C a b T i z
 | left {p q r s u v i j} : C p i → C q j → Walk t C a b u i j →
    Walk t C a b (fork p q r s u v) i j
 | right {p q r s u v i j} : C r i → C s j → Walk t C a b v i j →
    Walk t C a b (fork p q r s u v) i j

variable {C : Check} {T : Tree}
theorem shrink {a' b' : Nat} (lo : a ≤ a') (hi : b' ≤ b)
    (h : Walk t C a b T i j) : Walk t C a' b' T i j := by
  induction h with
  | skip g => exact .skip (fun x h k => g x (by omega) (by omega))
  | tick g => exact .tick g
  | join _ _ l r => exact .join l r
  | left f g _ l => exact .left f g l
  | right f g _ r => exact .right f g r

def Fits (x : R) (P Q : Lang) := ∀ u v, P u → L x v → Q (u++v)
def Built (x : R) (P Q : Lang) (T : Tree) :=
  ∀ (m N : Nat) (t : Tape) (i j : Nat), i ≤ j → j ≤ N →
    P (seg t 0 i) → L x (seg t i j) → (∀ u, Q u → Safe m (u ++ seg t j N)) →
    Walk t (Port m N t) 0 N T i j

theorem parts {u v : W} (h : i ≤ j) (e : seg t i j = u ++ v) :
    ∃ k, i ≤ k ∧ k ≤ j ∧ seg t i k = u ∧ seg t k j = v := by
  have H := congrArg List.length e
  simp at H
  refine ⟨i+u.length, by omega, by omega, ?_⟩
  have E := (glue (t:=t) (j:=i+u.length) (i:=i) (z:=j) (by omega) (by omega)).trans e
  exact List.append_inj E (by simp)


theorem ports {P Q : Lang} {x : R} (f : Fits x P Q) {N : Nat}
    (lo : i ≤ j) (hi : j ≤ N) (p : P (seg t 0 i)) (h : L x (seg t i j))
    (q : ∀ u, Q u → Safe m (u ++ seg t j N)) :
    Port m N t P i ∧ Port m N t Q j := by
  refine ⟨⟨p, fun u pu => ?_⟩, ⟨?_, q⟩⟩
  · have H := q _ (f u _ pu h)
    rwa [List.append_assoc, glue lo hi] at H
  · rw [← glue (Nat.zero_le i) lo]
    exact f _ _ p h

theorem compile (x : R) (P Q : Lang) (f : Fits x P Q) :
    ∃ T, wt T ≤ size x ∧ Built x P Q T := by
  induction x generalizing P Q with
  | void =>
    exact ⟨tip none, by simp [wt,size], fun _ _ _ _ _ _ _ _ h => False.elim h⟩
  | eps =>
    refine ⟨tip none, by simp [wt,size], ?_⟩
    intro m N t i j l u p h q
    have H := congrArg List.length (show seg t i j = [] from h)
    simp at H
    exact .skip (fun _ _ _ _ _ => by omega)
  | lit x =>
    refine ⟨tip (some x), by simp [wt,size], ?_⟩
    intro m N t i j l u p h q
    change seg t i j = [x] at h
    have H := congrArg List.length h
    simp at H
    have e := see (t:=t) (i:=i) (z:=0) (j:=j) (by omega)
    rw [h] at e
    rw [show j=i+1 by omega]
    exact .tick (by simpa using e.symm)
  | alt x y ix iy =>
    obtain ⟨U,u,hu⟩ := ix P Q (fun a b p h => f a b p (Or.inl h))
    obtain ⟨V,v,hv⟩ := iy P Q (fun a b p h => f a b p (Or.inr h))
    refine ⟨fork P Q P Q U V, by simp [size,wt]; omega, ?_⟩
    intro m N t i j l s p h q
    obtain ⟨e,d⟩ := ports f l s p h q
    cases h with
    | inl g => exact .left e d (hu _ _ _ _ _ l s p g q)
    | inr g => exact .right e d (hv _ _ _ _ _ l s p g q)
  | cat x y ix iy =>
    let D := prod P (L x)
    have fx : Fits x P D := fun a b p h => ⟨a,b,p,h,rfl⟩
    have fy : Fits y D Q := by
      rintro _ c ⟨a,b,p,h,rfl⟩ g
      rw [List.append_assoc]
      exact f a _ p ⟨b,c,h,g,rfl⟩
    obtain ⟨U,u,hu⟩ := ix P D fx
    obtain ⟨V,v,hv⟩ := iy D Q fy
    refine ⟨fork P D D Q U V, by simp [size,wt]; omega, ?_⟩
    intro m N t i j l s p h q
    obtain ⟨e,d⟩ := ports f l s p h q
    obtain ⟨a,b,ha,hb,eq⟩ := h
    obtain ⟨k,l',s',rfl,rfl⟩ := parts l eq
    have dk : D (seg t 0 k) := ⟨_,_,p,ha,(glue (Nat.zero_le i) l').symm⟩
    have c := (ports fy s' s dk hb q).1
    exact .join (.left e c (hu _ _ _ _ _ l' (by omega) p ha c.2))
                (.right c d (hv _ _ _ _ _ s' s dk hb q))
  | star x ix =>
    let D := prod P (Rep (L x))
    have fx : Fits x D D := by
      rintro _ c ⟨a,b,p,h,rfl⟩ g
      exact ⟨a,b++c,p,.snoc h g,List.append_assoc ..⟩
    obtain ⟨U,u,hu⟩ := ix D D fx
    refine ⟨fork D D D D U (tip none), by simp [wt,size]; omega, ?_⟩
    intro m N t i j l s p h q
    have ds : ∀ w, D w → Safe m (w ++ seg t j N) := by
      rintro _ ⟨a,b,g,h,rfl⟩
      exact q _ (f _ _ g h)
    clear q
    change Rep (L x) (seg t i j) at h
    generalize he : seg t i j = w at h
    induction h generalizing j with
    | nil =>
      have E := congrArg List.length he
      simp at E
      exact .skip (fun _ _ _ _ _ => by omega)
    | @snoc a b h g ih =>
      obtain ⟨k,l',s',rfl,rfl⟩ := parts l he
      have dk : D (seg t 0 k) := ⟨_,_,p,h,(glue (Nat.zero_le i) l').symm⟩
      obtain ⟨c,d⟩ := ports fx s' s dk g ds
      exact .join (ih k l' (by omega) c.2 rfl) (.left c d (hu _ _ _ _ _ s' s dk g ds))


def Sub (t : Tape) (C : Check) (a b : Nat) (T U : Tree) :=
  ∀ i j, Walk t C a b T i j → Walk t C a b U i j
def Lift (t : Tape) (C : Check) (a b : Nat) (p q : Lang) (T U : Tree) :=
  ∀ i j, C p i → C q j → Walk t C a b T i j → Walk t C a b U i j
theorem transfer {p q r s : Lang} {u v u' v' : Tree}
    (l : Lift t C a b p q u u') (d : Lift t C a b r s v v') :
    Sub t C a b (fork p q r s u v) (fork p q r s u' v') := by
  intro i j h
  generalize e : fork p q r s u v = T at h
  induction h with
  | skip g => exact .skip g
  | tick => cases e
  | join _ _ x y => exact .join (x e) (y e)
  | left f g h _ => cases e; exact .left f g (l _ _ f g h)
  | right f g h _ => cases e; exact .right f g (d _ _ f g h)

def Covers (t : Tape) (C : Check) (a b : Nat) (T : Tree) :=
  ∃ i j, i ≤ a ∧ b ≤ j ∧ Walk t C a b T i j
def Avoid (C : Check) (a b : Nat) (p : Lang) :=
  ∀ x, a < x → x < b → ¬ C p x
-- The old tree can be read with a hole if the removed part cannot cover.
def Split (T U V : Tree) (p q : Lang) :=
  ∀ (t : Tape) (C : Check) (a b : Nat), Avoid C a b p → Avoid C a b q →
    ¬ Covers t C a b U → Sub t C a b T V
theorem kill {p q : Lang} (f : Avoid C a b p) (g : Avoid C a b q)
    (h : ¬ Covers t C a b T) : Lift t C a b p q T (tip none) := by
  intro i j pi qj w
  apply Walk.skip
  intro x ax xb ix xj
  apply h
  exact ⟨i,j,by apply Classical.byContradiction; intro e; exact f i (by omega) (by omega) pi,
    by apply Classical.byContradiction; intro e; exact g j (by omega) (by omega) qj,w⟩

theorem splitTree (T : Tree) (n : Nat) (pos : 0 < n) (big : n < wt T) :
    ∃ U V p q, n/2 < wt U ∧ wt U ≤ n ∧ wt U + wt V = wt T ∧ Split T U V p q := by
  induction T with
  | tip x => cases x <;> simp [wt] at big <;> omega
  | fork p q r s u v ih jh =>
    simp only [wt] at big
    by_cases hu : n < wt u
    · obtain ⟨U,V,f,g,A,B,D,E⟩ := ih hu
      refine ⟨U,fork p q r s V v,f,g,A,B,by simp [wt]; omega,?_⟩
      intro t C a b F G H
      exact transfer (fun i j _ _ => E t C a b F G H i j) (fun _ _ _ _ x => x)
    by_cases hv : n < wt v
    · obtain ⟨U,V,f,g,A,B,D,E⟩ := jh hv
      refine ⟨U,fork p q r s u V,f,g,A,B,by simp [wt]; omega,?_⟩
      intro t C a b F G H
      exact transfer (fun _ _ _ _ x => x) (fun i j _ _ => E t C a b F G H i j)
    by_cases h : n/2 < wt u
    · refine ⟨u,fork p q r s (tip none) v,p,q,h,by omega,by simp [wt],?_⟩
      intro t C a b F G H
      exact transfer (kill F G H) (fun _ _ _ _ x => x)
    · refine ⟨v,fork p q r s u (tip none),r,s,by omega,by omega,by simp [wt]; omega,?_⟩
      intro t C a b F G H
      exact transfer (fun _ _ _ _ x => x) (kill F G H)

def has (x : A) : Tree → Prop
 | tip y => y = some x
 | fork _ _ _ _ u v => has x u ∨ has x v
theorem used (h : Walk t C a b T i j) (x : Nat) (l : a ≤ x) (r : x < b)
    (g : i ≤ x) (d : x < j) : has (t x) T := by
  induction h with
  | skip e => exact False.elim (e x l r g d)
  | @tick y k e => rw [show x=k by omega, e]; rfl
  | @join _ i j z _ _ ih jh =>
    by_cases e : x < j
    all_goals first | exact ih g (by omega) | exact jh (by omega) d
  | left _ _ _ ih => exact Or.inl (ih g d)
  | right _ _ _ ih => exact Or.inr (ih g d)
theorem heavy (h : has 0 T) (g : has 1 T) : 2 ≤ wt T := by
  have aux : ∀ (x : A) (U : Tree), has x U → 1 ≤ wt U := by
    intro x U
    induction U with
    | tip y => cases y <;> simp [has,wt]
    | fork p q r s u v l d =>
      simp only [has,wt]; rintro (a|b)
      · have := l a; omega
      · have := d b; omega
  induction T with
  | tip y => simp [has] at h g; rw [h] at g; contradiction
  | fork p q r s u v l d =>
    simp only [has] at h g
    simp only [wt]
    rcases h with h|h <;> rcases g with g|g
    · have := l h g; omega
    · have := aux _ _ h; have := aux _ _ g; omega
    · have := aux _ _ h; have := aux _ _ g; omega
    · have := d h g; omega


-- Three tracks per chunk. A block is echoed, inverted, two chunks later.
abbrev Code (k : Nat) := Fin k → Bool
variable {k : Nat}
def B (k : Nat) := 3*k
def gap (k : Nat) := 2*B k
def pos (k r : Nat) := r * B k
def atBit (k r : Nat) := pos k r + r%3*k
def bit (x : Bool) : A := if x then 1 else 0
def cell (X : Nat → Code k) (r c : Nat) (u : Fin k) : A :=
  if c = r%3 then bit (X r u)
  else if c = (r+1)%3 ∧ 2 ≤ r then bit (!(X (r-2) u))
  else 0
def tape (hk : 0 < k) (X : Nat → Code k) (i : Nat) : A :=
  cell X (i/B k) ((i%B k)/k) ⟨i%k,Nat.mod_lt _ hk⟩

theorem tapeSafe (hk : 0 < k) (X : Nat → Code k) (i : Nat)
    (h : tape hk X i = 1) : tape hk X (i+gap k) ≠ 1 := by
  have hb : 0 < B k := by unfold B; omega
  have E : gap k = B k * 2 := by unfold gap; omega
  have F : i % k = (i+gap k) % k := by
    rw [show gap k = k*6 by unfold gap B; omega, Nat.add_mul_mod_self_left]
  have G : (⟨(i+gap k)%k,Nat.mod_lt _ hk⟩ : Fin k) = ⟨i%k,Nat.mod_lt _ hk⟩ :=
    Fin.ext F.symm
  unfold tape at *
  rw [G, E, Nat.add_mul_div_left _ _ hb, Nat.add_mul_mod_self_left]
  generalize i/B k = r at *
  unfold cell at *
  split at h
  · rename_i e
    rw [ite_eq_right (by omega),ite_eq_left (by constructor <;> omega),Nat.add_sub_cancel]
    unfold bit at *
    split at h
    · rename_i H; simp [H]
    · contradiction
  · split at h
    · rw [ite_eq_right (by omega),ite_eq_right (by omega)]; decide
    · contradiction

theorem locate (hk : 0 < k) (X : Nat → Code k) (r c : Nat) (hc : c < 3) (u : Fin k) :
    tape hk X (pos k r + c*k + u.val) = cell X r c u := by
  have hb : 0 < B k := by unfold B; omega
  have H : c*k+u.val < B k := by
    unfold B
    have := Nat.mul_le_mul_right k (show c+1 ≤ 3 by omega)
    rw [Nat.add_mul] at this
    omega
  have e : pos k r + c*k + u.val = c*k+u.val+B k*r := by
    unfold pos; rw [Nat.mul_comm r]; omega
  have g : (pos k r + c*k + u.val)%k = u.val := by
    rw [show pos k r + c*k + u.val = u.val+k*(3*r+c) by
          unfold pos B
          rw [Nat.mul_add,← Nat.mul_assoc k 3 r, Nat.mul_comm k 3, Nat.mul_comm k c,
              Nat.mul_comm r]; omega, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt u.isLt]
  have f : (⟨_,Nat.mod_lt _ hk⟩ : Fin k) = u := Fin.ext g
  unfold tape
  rw [f,e,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt H,Nat.zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt H,Nat.mul_comm c k,
      Nat.add_comm (k*c), Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt u.isLt,Nat.zero_add]

theorem firstBit (hk : 0 < k) (X : Nat → Code k) (r : Nat) (u : Fin k) :
    tape hk X (atBit k r + u.val) = bit (X r u) := by
  rw [atBit, locate hk X r _ (by omega)]; simp [cell]
theorem secondBit (hk : 0 < k) (X : Nat → Code k) (r : Nat) (u : Fin k) :
    tape hk X (atBit k r + u.val + gap k) = bit (!(X r u)) := by
  have e : atBit k r + u.val + gap k = pos k (r+2) + r%3*k + u.val := by
    unfold atBit pos gap; rw [Nat.add_mul]; omega
  rw [e,locate hk X _ _ (by omega),cell,ite_eq_right (by omega),ite_eq_left (by constructor <;> omega),
      Nat.add_sub_cancel]
theorem span (r : Nat) : pos k r ≤ atBit k r ∧ atBit k r + k ≤ pos k (r+1) := by
  have := Nat.mul_le_mul_right k (show r%3+1 ≤ 3 by omega)
  rw [Nat.add_mul] at this
  unfold atBit pos B
  rw [Nat.add_mul]; omega
theorem mono (h : i ≤ j) : pos k i ≤ pos k j := Nat.mul_le_mul_right _ h
theorem advance (r : Nat) : pos k (r+2) = pos k r + gap k := by
  unfold pos gap; rw [Nat.add_mul]


-- Reconstruct the block using only the port and the relative offset.
open Classical in
noncomputable def readCode (k : Nat) (P : Lang) (d : Nat) : Code k :=
  fun u => decide (∃ w, P w ∧ d ≤ w.length ∧ w[w.length-d+u.val]? = some 1)
noncomputable def banned (k : Nat) (P : Lang) :=
  (List.range (gap k+1)).map (readCode k P)

theorem decode (hk : 0 < k) (X : Nat → Code k) (r N : Nat) (P : Lang)
    (lo : pos k (r+1) ≤ i) (hi : i < pos k (r+2)) (end' : pos k (r+3) ≤ N)
    (h : Port (gap k) N (tape hk X) P i) : X r ∈ banned k P := by
  let d := i-atBit k r
  have H := span (k:=k) r
  have D := advance (k:=k) r
  have E := advance (k:=k) (r+1)
  change pos k (r+3) = _ at E
  have hd : d ≤ gap k := by unfold d; omega
  refine List.mem_map.mpr ⟨d,List.mem_range.mpr (by omega),?_⟩
  funext u
  classical
  unfold readCode
  have small : atBit k r + u.val < i := by omega
  cases e : X r u with
  | true =>
    apply decide_eq_true
    refine ⟨_,h.1,by simp; unfold d; omega,?_⟩
    rw [lenSeg, show i-0-d+u.val = atBit k r+u.val by unfold d; omega,
        see (by omega), Nat.zero_add, firstBit, e]
    rfl
  | false =>
    apply decide_eq_false
    rintro ⟨w,p,l,g⟩
    apply h.2 w p (w.length-d+u.val)
    · rw [List.getElem?_append_left (by unfold d at *; omega)]
      exact g
    · rw [List.getElem?_append_right (by omega),
          show w.length-d+u.val+gap k-w.length = atBit k r+u.val+gap k-i by unfold d at *; omega,
          see (by omega), show i+(atBit k r+u.val+gap k-i)=atBit k r+u.val+gap k by omega,
          secondBit,e]
      rfl

theorem avoidCuts (hk : 0 < k) (X : Nat → Code k) (s e N : Nat) (P : Lang)
    (en : pos k (e+2) ≤ N) (ok : ∀ r, s ≤ r → r < e → X r ∉ banned k P) :
    Avoid (Port (gap k) N (tape hk X)) (pos k (s+1)) (pos k (e+1)) P := by
  intro x lo hi h
  have hb : 0 < B k := by unfold B; omega
  have a : s+1 ≤ x/B k := (Nat.le_div_iff_mul_le hb).mpr (Nat.le_of_lt lo)
  have b : x/B k < e+1 := (Nat.div_lt_iff_lt_mul hb).mpr hi
  let r := x/B k-1
  have hr : r+1 = x/B k := by unfold r; omega
  apply ok r (by omega) (by omega)
  apply decode hk X r N _ _ _ _ h
  · exact (Nat.le_div_iff_mul_le hb).mp (by omega)
  · exact (Nat.div_lt_iff_lt_mul hb).mp (by omega)
  · exact Nat.le_trans (mono (by omega)) en

theorem baseBad (hk : 0 < k) (X : Nat → Code k) (s : Nat) (C : Check)
    (h : Covers (tape hk X) C (pos k (s+1)) (pos k (s+4)) T) : 2 ≤ wt T := by
  obtain ⟨i,j,l,d,w⟩ := h
  let r := s+1
  let u : Fin k := ⟨0,hk⟩
  have A := span (k:=k) r
  have E := advance (k:=k) (r+1)
  change pos k (s+4) = _ at E
  have M : pos k (s+1) = pos k r := rfl
  have y := used w (atBit k r+u.val) (by omega) (by omega) (by omega) (by omega)
  have z := used w (atBit k r+u.val+gap k) (by omega) (by omega) (by omega) (by omega)
  rw [firstBit] at y
  rw [secondBit] at z
  cases hx : X r u <;> rw [hx] at y z
  · exact heavy y z
  · exact heavy z y


theorem fresh (k : Nat) (F : List (Code k)) (h : F.length < 2^k) : ∃ x, x ∉ F := by
  induction k with
  | zero =>
    have : F = [] := List.eq_nil_of_length_eq_zero (by rw [Nat.pow_zero] at h; omega)
    exact ⟨fun _ => false,by simp [this]⟩
  | succ k ih =>
    let tst := fun x : Code (k+1) => x 0
    have count : (F.filter tst).length + (F.filter (fun x => !(tst x))).length = F.length := by
      clear h
      induction F with
      | nil => rfl
      | cons x l hl => cases e : tst x <;> simp [List.filter,e] <;> omega
    rw [Nat.pow_succ] at h
    obtain ⟨b,small⟩ : ∃ b : Bool, (F.filter (fun x => tst x == b)).length < 2^k := by
      by_cases t : (F.filter tst).length < 2^k
      · exact ⟨true,by simpa using t⟩
      · refine ⟨false,?_⟩
        simp; omega
    let tail := fun x : Code (k+1) => fun i : Fin k => x i.succ
    obtain ⟨y,hy⟩ := ih ((F.filter (fun x => tst x == b)).map tail) (by simpa)
    refine ⟨Fin.cases b y,fun e => hy (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨e,?_⟩,?_⟩)⟩
    · simp [tst]
    · funext i; simp [tail]

-- The next threshold leaves enough room for two recursive obstructions.
def cap : Nat → Nat
 | 0 => 1
 | d+1 => cap d + cap d / 2 + 1
theorem capPos (d : Nat) : 0 < cap d := by cases d <;> simp [cap]
theorem capGrow (n : Nat) : 2^n ≤ cap (2*n) := by
  induction n with
  | zero => decide
  | succ n h =>
    rw [Nat.pow_succ, Nat.mul_succ 2 n, cap, cap]
    omega

-- The adversary specifies finitely many consecutive chunk labels.
def Blocked (hk : 0 < k) (T : Tree) (s e : Nat) (X : Nat → Code k) :=
  ∀ (Y : Nat → Code k) (N : Nat), (∀ i, s ≤ i → i < e → X i = Y i) →
   pos k (e+2) ≤ N →
   ¬ Covers (tape hk Y) (Port (gap k) N (tape hk Y)) (pos k (s+1)) (pos k (e+1)) T

theorem obstacle (hk : 0 < k) (d : Nat) (T : Tree) (small : wt T ≤ cap d)
    (s : Nat) (F : List (Code k)) (room : F.length + d*(2*(gap k+1)) < 2^k) :
    ∃ e X, s < e ∧ (∀ i, s ≤ i → i < e → X i ∉ F) ∧ Blocked hk T s e X := by
  induction d generalizing T s F with
  | zero =>
    obtain ⟨x,hx⟩ := fresh k F (by omega)
    refine ⟨s+3,fun _ => x,by omega,fun _ _ _ => hx,?_⟩
    intro Y N _ _ h
    have := baseBad hk Y s _ h
    rw [cap] at small
    omega
  | succ d ih =>
    rw [Nat.succ_mul] at room
    by_cases tiny : wt T ≤ cap d
    · exact ih T tiny s F (by omega)
    obtain ⟨U,V,p,q,l,r,E,D⟩ := splitTree T _ (capPos d) (by omega)
    rw [cap] at small
    let G := F ++ banned k p ++ banned k q
    have room' : G.length + d*(2*(gap k+1)) < 2^k := by
      simp [G,banned]; omega
    obtain ⟨z,X,lz,hX,gX⟩ := ih U r s G room'
    obtain ⟨e,Y,ze,hY,gY⟩ := ih V (by omega) z G room'
    let Z := fun i => if i < z then X i else Y i
    have nz : ∀ i, s ≤ i → i < e → Z i ∉ G := by
      intro i a b; unfold Z; split
      · exact hX i a (by omega)
      · exact hY i (by omega) b
    refine ⟨e,Z,by omega,fun i a b h => nz i a b (by simp [G,h]),?_⟩
    intro W N eq en h
    have ok : ∀ i, s ≤ i → i < e → W i ∉ G := by
      intro i a b; rw [← eq i a b]; exact nz i a b
    have f := avoidCuts hk W s e N p en (fun i a b h => ok i a b (by simp [G,h]))
    have g := avoidCuts hk W s e N q en (fun i a b h => ok i a b (by simp [G,h]))
    have ux := gX W N (fun i a b => by simpa [Z,b] using eq i a (by omega))
      (Nat.le_trans (mono (by omega)) en)
    have vy := gY W N (fun i a b => by simpa [Z,Nat.not_lt.mpr a] using eq i (by omega) b) en
    obtain ⟨i,j,lo,hi,w⟩ := h
    have A := mono (k:=k) (show s+1 ≤ z+1 by omega)
    have B' := mono (k:=k) (show z+1 ≤ e+1 by omega)
    apply vy
    refine ⟨i,j,by omega,hi,shrink A (Nat.le_refl _) (D _ _ _ _ f g ?_ i j w)⟩
    rintro ⟨u,v,x,y,H⟩
    exact ux ⟨u,v,x,by omega,shrink (Nat.le_refl _) B' H⟩


theorem segmentSafe (hk : 0 < k) (X : Nat → Code k) (N : Nat) :
    Safe (gap k) (seg (tape hk X) 0 N) := by
  intro i h g
  have h' := (List.getElem?_eq_some_iff.mp h).choose
  have g' := (List.getElem?_eq_some_iff.mp g).choose
  simp only [lenSeg,Nat.sub_zero] at h' g'
  rw [see (by omega), Nat.zero_add] at h g
  exact tapeSafe hk X i (Option.some.inj h) (Option.some.inj g)

-- Separation suffices: positive examples need only be whole-chunk prefixes.
theorem separation (hk : 0 < k) (d : Nat) (room : d*(2*(gap k+1)) < 2^k)
    (x : R) (sound : ∀ w, L x w → Safe (gap k) w)
    (test : ∀ X r, L x (seg (tape hk X) 0 (pos k r))) : cap d < size x := by
  let P : Lang := fun w => w = []
  have f : Fits x P (Safe (gap k)) := by
    intro u v g h
    change u = [] at g
    rw [g,List.nil_append]; exact sound v h
  obtain ⟨T,s,H⟩ := compile x P _ f
  apply Nat.lt_of_not_ge
  intro tiny
  obtain ⟨e,X,_,_,bad⟩ := obstacle hk d T (Nat.le_trans s tiny) 0 [] (by simpa)
  let N := pos k (e+2)
  have h := H (gap k) N (tape hk X) 0 N (by omega) (by omega) (by simp [P])
    (test X (e+2)) (by simp)
  have hi : pos k (e+1) ≤ N := mono (by omega)
  exact bad X N (fun _ _ _ => rfl) (Nat.le_refl _)
    ⟨0,N,Nat.zero_le _,hi,shrink (Nat.zero_le _) hi h⟩

theorem lower (hk : 0 < k) (d : Nat) (room : d*(2*(gap k+1)) < 2^k)
    (x : R) (hx : ∀ w, L x w ↔ Safe (gap k) w) : cap d < size x :=
  separation hk d room x (fun w => (hx w).mp)
    (fun X r => (hx _).mpr (segmentSafe hk X (pos k r)))

def any : R := alt (alt (lit 0) (lit 1)) (alt (lit 2) (lit 3))
def many : Nat → R
 | 0 => eps
 | j+1 => cat any (many j)
def pattern (l : Nat) : R :=
  cat (star any) (cat (lit 1) (cat (many l) (cat (lit 1) (star any))))
theorem any_iff (w : W) : L any w ↔ ∃ a, w = [a] := by
  simp only [any,L]
  constructor
  · rintro ((rfl|rfl)|(rfl|rfl)) <;> exact ⟨_,rfl⟩
  · rintro ⟨a,rfl⟩
    have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 :=
      (by decide : ∀ z : A, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) a
    simpa [or_assoc] using this
theorem many_iff (l : Nat) (w : W) : L (many l) w ↔ w.length = l := by
  induction l generalizing w with
  | zero => simp [many,L]
  | succ l h =>
    simp only [many,L,prod,any_iff,h]
    constructor
    · rintro ⟨u,v,⟨a,rfl⟩,e,rfl⟩; simp [e]
    · cases w with
      | nil => simp
      | cons a t => exact fun e => ⟨[a],t,⟨a,rfl⟩,by simpa using e,rfl⟩
theorem allWords (w : W) : L (star any) w := by
  suffices ∀ u v, Rep (L any) u → Rep (L any) (u++v) from this [] w .nil
  intro u v
  induction v generalizing u with
  | nil => simp
  | cons a t ih =>
    intro h
    simpa using ih (u++[a]) (.snoc h ((any_iff _).mpr ⟨a,rfl⟩))

theorem pattern_iff (l : Nat) (w : W) : L (pattern l) w ↔ ¬ Safe (l+1) w := by
  constructor
  · rintro ⟨u,_,_,⟨_,_,(rfl : _ = [1]),⟨v,_,hv,⟨_,b,(rfl : _ = [1]),_,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    have e := (many_iff _ _).mp hv
    intro h
    apply h u.length
    · simp
    · rw [List.getElem?_append_right (by omega),
          show u.length+(l+1)-u.length = l+1 by omega]
      change (v++([1]++b))[l]? = some 1
      rw [List.getElem?_append_right (by omega),e]
      simp
  · intro h
    unfold Safe at h
    obtain ⟨i,g⟩ := Classical.not_forall.mp h
    have h₁ : w[i]? = some 1 := Classical.byContradiction (fun n => g (fun e => False.elim (n e)))
    have h₂ : w[i+(l+1)]? = some 1 := Classical.byContradiction (fun n => g (fun _ => n))
    obtain ⟨a,e⟩ := List.getElem?_eq_some_iff.mp h₁
    let v := w.drop (i+1)
    have b : v[l]? = some 1 := by
      unfold v; rw [List.getElem?_drop,show i+1+l=i+(l+1) by omega]; exact h₂
    obtain ⟨c,d⟩ := List.getElem?_eq_some_iff.mp b
    refine ⟨w.take i,w.drop i,allWords _,?_,(List.take_append_drop ..).symm⟩
    rw [List.drop_eq_getElem_cons a,e]
    refine ⟨[1],v,rfl,?_,rfl⟩
    refine ⟨v.take l,v.drop l,(many_iff ..).mpr (List.length_take_of_le (by omega)),?_,
      (List.take_append_drop ..).symm⟩
    rw [List.drop_eq_getElem_cons c,d]
    exact ⟨[1],_,rfl,allWords _,rfl⟩


theorem pattern_size (l : Nat) : size (pattern l) = 8*l+23 := by
  have H : size (many l) = 8*l+1 := by
    induction l with
    | zero => rfl
    | succ j h => simp only [many,size,any,h]; omega
  simp only [pattern,size,H,any]; omega

theorem budget (n : Nat) :
    (2*2^n)*(2*(gap (2*n+12)+1)) < 2^(2*n+12) := by
  have h := Nat.lt_two_pow_self (n:=n)
  rw [show 2*n+12=n+(n+12) by omega,Nat.pow_add,Nat.pow_add,
      Nat.mul_comm 2 (2^n), Nat.mul_assoc]
  apply Nat.mul_lt_mul_of_pos_left _ (by omega)
  unfold gap B; omega

theorem fixedGap (n : Nat) (x : R)
    (hx : ∀ w, L x w ↔ ¬ L (pattern (gap (2*n+12)-1)) w) :
    2^(2^n) < size x := by
  apply Nat.lt_of_le_of_lt (capGrow (2^n))
  apply lower (by omega) _ (budget n) x
  intro w
  rw [hx,pattern_iff,show gap (2*n+12)-1+1=gap (2*n+12) by unfold gap B; omega]
  exact Classical.not_not

theorem inputSize (n : Nat) :
    size (pattern (gap (2*n+12)-1)) = 96*n+591 := by
  rw [pattern_size]; unfold gap B; omega

theorem tocl12_2 (n : Nat) (hn : 0 < n) :
    ∃ r : R, size r ≤ 687*n ∧
      ∀ x : R, (∀ w, L x w ↔ ¬ L r w) → 2^(2^n) ≤ size x := by
  refine ⟨pattern (gap (2*n+12)-1), ?_, fun x hx => Nat.le_of_lt (fixedGap n x hx)⟩
  rw [inputSize]; omega

#check separation
#check fixedGap
#check inputSize
#check tocl12_2
#print axioms compile
#print axioms splitTree
#print axioms tapeSafe
#print axioms decode
#print axioms obstacle
#print axioms separation
#print axioms lower
#print axioms pattern_iff
#print axioms pattern_size
#print axioms budget
#print axioms fixedGap
#print axioms inputSize
#print axioms tocl12_2
end Gap
