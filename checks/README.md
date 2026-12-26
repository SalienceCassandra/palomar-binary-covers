# Independent computation for binary signings

Run these commands in this directory with Python 3.10 or newer and its standard library. Keep assertions enabled. The programs regenerate the CSV and JSON certificates from scratch and overwrite the logs when redirected as shown.

```sh
python3 -B check.py > check.log
python3 -B k5.py > k5.log
tail -n 1 check.log
tail -n 1 k5.log
```

Both programs should exit with code zero and the last line of each log should start with `PASS`. The programs use integer arithmetic throughout. They require neither the original enumeration scripts nor Lean.

## Encodings and spectral test

For the signed biadjacency matrix B of K(d,d), encode a negative sign by one. Switching makes row and column zero positive. The remaining square is stored in row-major order starting at the least significant bit. For indices i,j starting at one, the bit position is (i−1)(d−1)+(j−1).

Each `Kdd_masks.csv` lists every normalized mask, the minimum number of negative edges under switching, its spectral status and the coefficients of two polynomials in descending order. The first polynomial is p(t) = det(tI − BBᵀ). The second is p(t + 4(d−1)). The determinant routine sums signed permutation products by storing partial coefficient vectors indexed by sets of used columns. It computes the new permutation sign from the number of earlier columns larger than the next column.

All roots are real by symmetry of the Gram matrix. Nonnegative coefficients of the shifted polynomial exclude positive roots. Conversely, when every root is nonpositive, the polynomial factors into monic linear terms with nonnegative coefficients. Thus a negative coefficient means rejection. Among the remaining masks, zero constant coefficient means equality at the spectral bound and all others pass strictly.

| Base | Masks | Rejected | Boundary | Strict |
|---|---:|---:|---:|---:|
| K(3,3) | 16 | 1 | 0 | 15 |
| K(4,4) | 512 | 17 | 24 | 471 |
| K(5,5) | 65,536 | 1,926 | 1,150 | 62,460 |

## K(4,4) subspaces and spectrum

`check.py` identifies the 16 nonzero rejected masks by normalizing every single-edge flip. It also verifies the spectral decisions using absolute row sums for passing Gram matrices and explicit Rayleigh vectors for failing ones. It checks the independent triple 3, 5, 14, the three passing pair sums and the failing sum 8.

For each subset of the 16 masks, the program computes its binary span rank. `K44_inclusion_exclusion.csv` records the resulting size and rank frequencies. A subset of rank j lies in exactly the Gaussian binomial [9−j choose r−j]₂ subspaces of dimension r. Inclusion–exclusion gives the first row below.

| Dimension | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Admissible | 1 | 495 | 39,475 | 630,003 | 2,042,247 | 1,204,575 | 96,403 | 597 | 1 | 0 |
| Maximal by inclusion | 0 | 0 | 0 | 0 | 0 | 0 | 46,440 | 342 | 1 | 0 |

For a second count in codimensions one to four, enumerate reduced row echelon parity-check matrices with no zero column. Coordinate vectors are forbidden, so this omits no admissible kernel. Check the remaining seven forbidden syndromes directly. A kernel is inclusion-maximal exactly when every nonzero quotient vector is the syndrome of a forbidden mask. A missing syndrome gives an admissible one-dimensional extension. With only 16 forbidden vectors, codimension at least five rules out maximality.

The only admissible hyperplane has normal 511. The script computes the Gram polynomial inventory for the 255 nontrivial characters of the generator matrix [I₈ | 1]. For every positive Gram root λ the adjacency spectrum has both signs of √λ, with multiplicity. A zero Gram root contributes twice its multiplicity. The full 2,048-vertex spectrum includes the trivial block, giving zero multiplicity 426 and multiplicity 24 at each spectral endpoint ±√12. See `summary.json` for all coefficients, counts and masks.

## K(5,5) switching supports

`k5.py` computes all 30 orbits of normalized masks under adjacent row and column swaps and transpose, renormalizing after each generator. It checks each member's spectral polynomial and all its minimum supports. Fixing the first column switch loses no possibilities because switching every row and every column has no effect. For each of 16 column choices, each row has a unique lower-weight orientation because its length is odd.

`K55_orbit_members.csv` maps each normalized mask to its smallest orbit representative and records membership in the separately enumerated three-edge matchings. `K55_orbits.csv` gives the number of switching classes per orbit, the polynomial pair and a histogram of minimum supports per class. Every minimum support has maximum degree at most two, since a vertex of degree at least three permits a weight reduction. Components are paths P or cycles C with the **number of edges** appended. For an even path, L or R identifies the side containing more vertices. A simultaneous swap of L and R is allowed. Isolated vertices are omitted.

All masks of minimum weight below three fail. At weight three, 400 path classes and 1,200 classes consisting of a two-edge path and a disjoint edge fail. The 600 three-edge matchings attain equality. At weight four, 100 four-cycle classes and 450 classes with two disjoint two-edge paths centered on opposite sides attain equality. Each of these 450 has two minimum supports. The 600 classes with both centers on the same side pass strictly. All other weight-four classes and all classes of larger minimum weight pass strictly.

## Optional second count of maximal kernels

With NumPy available, run `python3 -B extension_check.py > extension_check.log`. This separate check enumerates nonzero syndrome columns in codimensions one through three without echelon reduction. It fixes the first column to a nonzero vector by transitivity, tests coverage of exactly the nonzero syndromes, restores all first-column choices and divides by the order of the general linear group. Coverage forces full rank. The final column reports 1, 342, and 46,440 maximal kernels in dimensions eight, seven, and six, respectively. The full echelon enumeration above also checks dimension five.

## Direct principal-minor test

Run python3 -B principal_minors.py after check.py. This second implementation uses NumPy and SymPy to calculate all principal minors in batches and compare the individual decisions against the exported census for all 66,064 masks. It also checks the Gram polynomial inventory for the even space separately.
