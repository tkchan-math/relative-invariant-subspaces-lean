import Relative.Proper

/-! ## One spatial change followed by the amplification
The tensor representation is supplied for arbitrary spatial automorphisms,
before the Walsh signs or an infinite subsequence are chosen. -/
namespace Relative
open Filter
open scoped Topology InnerProductSpace
noncomputable section
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  {G H K L : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {R : Type*} [NormedRing R] [StarRing R] [NormOneClass R] [NormedAlgebra ℂ R]

structure Block (φ : A →ₗ[ℂ] ℂ) (X : A) where
  a : A
  b : A
  Z : A
  H : unitary A
  ha : a*a = a
  hb : b*b = b
  hab : a*b = 0
  hba : b*a = 0
  ht : a+b = 1
  hx : X*X = 1
  hxa : X*a = a*X
  hxb : X*b = b*X
  hza : Z*a = a*Z
  hzb : Z*b = b*Z
  anti : X*Z = -(Z*X)
  sa : star a = a
  sb : star b = b
  sx : star X = X
  ca : ∀ y, φ (a*y) = φ (y*a)
  cb : ∀ y, φ (b*y) = φ (y*b)
  cx : ∀ y, φ (X*y) = φ (y*X)
  ch : ∀ y, φ (H.val*y) = φ (y*H.val)
  had : H.val*X*star H.val = Z

namespace Block
variable {φ : A →ₗ[ℂ] ℂ} {X : A} (p : Block φ X)

def changeSite : A := (p.a + p.b*X)*p.H.val
def sign : A := (p.a-p.b)*p.Z

theorem local_map :
    ∃ V : unitary A, V.val = p.changeSite ∧ Unitary.conjStarAlgAut ℂ A V X = p.sign ∧
      ∀ y, φ (Unitary.conjStarAlgAut ℂ A V y) = φ y :=
  site_change φ p.a p.b X p.Z p.H p.ha p.hb p.hab p.hba p.ht p.hx p.hxa p.hxb
    p.hza p.hzb p.anti p.sa p.sb p.sx p.ca p.cb p.cx p.ch p.had
end Block

/-- Prefix subalgebras are used as sets. The two support conditions on
them are plain commutation and closure for disjoint matrix blocks. -/
structure SiteData (M : VonNeumannAlgebra H) (B : VonNeumannAlgebra G)
    (a : R) (e : (G →L[ℂ] G) → G →L[ℂ] G) (j : ℕ → ℕ)
    (u : ℕ → G →L[ℂ] G) (semi : Prop) (A K L I : Type*)
    [Ring A] [StarRing A] [Algebra ℂ A] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] where
  φ : A →ₗ[ℂ] ℂ
  X : ℕ → A
  b : ∀ n, Block φ (X n)
  D : ℕ → Set A
  cover : ∀ x, ∃ n, x ∈ D n
  earlier : ∀ n k, k < n → ∀ V : unitary A, V.val = (b k).changeSite →
    Set.MapsTo (Unitary.conjStarAlgAut ℂ A V) (D n) (D n)
  later : ∀ n k, n ≤ k → ∀ V : unitary A, V.val = (b k).changeSite →
    ∀ x ∈ D n, Unitary.conjStarAlgAut ℂ A V x = x
  past : ∀ n k, k < n → ∀ V : unitary A, V.val = (b k).changeSite →
    Unitary.conjStarAlgAut ℂ A V (X n) = X n
  localize : ∀ n, (b n).sign ∈ D (n+1)
  ev : A →ₗ[ℂ] L
  hd : DenseRange ev
  nsq : ∀ y, ‖ev y‖^2 = (φ (star y * y)).re
  π : A → L →L[ℂ] L
  rep : ∀ x y, π x (ev y) = ev (x*y)
  N : VonNeumannAlgebra L
  bicommutant : ∀ x, x ∈ N ↔
    ∀ z : L →L[ℂ] L, (∀ y, z * π y = π y * z) → x*z = z*x
  base : (L →L[ℂ] L) → G →L[ℂ] G
  identify : ∀ k, base (π (b k).sign) = u k
  tensor : ∀ V : L ≃ₗᵢ[ℂ] L, (∀ x, V.conjStarAlgEquiv x ∈ N ↔ x ∈ N) →
    Nonempty (Amplification M B a e j (fun k => base (V.conjStarAlgEquiv (π (X k)))) semi K I)

variable {M : VonNeumannAlgebra H} {B : VonNeumannAlgebra G}
  {a : R} {e : (G →L[ℂ] G) → G →L[ℂ] G} {j : ℕ → ℕ}
  {u : ℕ → G →L[ℂ] G} {semi : Prop} {I : Type*}

omit [NormOneClass R] in
theorem realize_sites (d : SiteData M B a e j u semi A K L I) :
    Nonempty (Amplification M B a e j u semi K I) := by
  choose V eq send preserve using fun k => (d.b k).local_map
  obtain ⟨α,inv,action,_⟩ := simultaneous_sites d.φ d.D d.X (fun k => (d.b k).sign)
    (fun k => Unitary.conjStarAlgAut ℂ A (V k)) d.cover
    (fun n k h => d.earlier n k h _ (eq k)) (fun n k h => d.later n k h _ (eq k))
    (fun n k h => d.past n k h _ (eq k)) d.localize send preserve
  obtain ⟨W,_,hw⟩ := spatial_extension d.φ α inv d.ev d.hd d.nsq d.π d.rep
  have h := d.tensor W (normalizes_generated d.π α W hw d.N d.bicommutant)
  simp_rw [hw,action,d.identify] at h
  exact h

/-- GNS coordinates for arbitrary finite words, followed by ordinary
matrix identities for every disjoint sequence and *every* sign choice. -/
inductive Binary (M : VonNeumannAlgebra H) (B : VonNeumannAlgebra G)
    (a : R) (e : (G →L[ℂ] G) → G →L[ℂ] G) (semi : Prop) : Prop where
  | mk {A K L I : Type} [Ring A] [StarRing A] [Algebra ℂ A] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] {Ω : G}
    {W : ℕ → ℕ → Type} [∀ m n, DecidableEq (W m n)]
    [∀ m n, Fintype (W m n)] [∀ m n, Nonempty (W m n)]
    (cyclic : Dense {z | ∃ b ∈ B.commutant, b Ω = z})
    (F : ∀ m n, Cylinder B Ω m n (W m n)) (v : ℕ → G)
    {J : ℕ → Type} (U : ∀ m, J m → G →L[ℂ] G)
    (un : ∀ m a w, ‖U m a w‖ = ‖w‖)
    (project : ∀ m a, ∀ᶠ n in atTop, ∀ w, (F m n).cut ∅ (U m a w) = (F m n).cut ∅ w)
    (disks : ∀ m i, ∃ C : Set G, IsClosed C ∧ Convex ℝ C ∧ v i ∈ C ∧
      (∀ a, Set.MapsTo (U m a) C C) ∧ (∀ w ∈ C, (∀ a, U m a w = w) → w = 0))
    (core : Set G) (total : Dense (Submodule.span ℂ (Set.range v ∪ core) : Set G))
    (P : G →L[ℂ] G) (zero : ∀ i, P (v i) = 0) (one : ∀ w ∈ core, P w = w)
    (contract : ∀ m n s, ‖(F m n).U s‖ ≤ 1)
    (orth : ∀ w ∈ core, ∀ i m n s, ⟪w,(F m n).U s (v i)⟫_ℂ = 0)
    (prefix_fix : ∀ w ∈ core, ∃ r, ∀ m ≥ r, ∀ n s, m < 2*(n+1) → (F m n).U s w = w)
    (u : ∀ m n, (W m n → Bool) → G →L[ℂ] G)
    (mem : ∀ m n s, u m n s ∈ B) (norm : ∀ m n s, ‖u m n s‖ ≤ 1)
    (action : ∀ x ∈ B, ∀ m n s, (F m n).U s (x Ω) = (u m n s * x * u m n s) Ω)
    (exp : ∀ x ∈ B, e x ∈ B ∧ P (x Ω) = e x Ω)
    (self : ∀ m n s, star (u m n s) = u m n s)
    (sites : ∀ (j n : ℕ → ℕ) (s : ∀ k, W (j k) (n k) → Bool),
      j 0 = 0 → StrictMono j → (∀ k, j (k+1) = 2 * (n k + 1)) →
      Nonempty (SiteData M B a e (fun k => j (k+1) - 1)
        (fun k => u (j k) (n k) (s k)) semi A K L I)) : Binary M B a e semi

theorem binary_application (input : Binary M B a e semi) : ProperConclusion M a semi := by
  cases input with
  | mk cyclic F v U un project disks core total P zero one contract orth prefix_fix u mem norm
      act exp self sites =>
    obtain ⟨j,n,s,start,inc,step,lim⟩ := sign_conjugations cyclic F v U un project disks
      core total P zero one contract orth prefix_fix u mem norm act e exp
    obtain ⟨d⟩ := sites j n s start inc step
    obtain ⟨m⟩ := realize_sites d
    refine amplify_selected m ?_ (fun k => self _ _ _) lim
    intro i l h
    change j (i+1) - 1 < j (l+1) - 1
    have lt : j (i+1) < j (l+1) := inc (Nat.succ_lt_succ h)
    have hp := step i
    omega
end
end Relative
