# Erdős Problem 99 for all large n: a Lean proof, edition for Lean 4.37.1

Hunter Clinton, Independent researcher (ORCID [0009-0004-5873-7053](https://orcid.org/0009-0004-5873-7053))

This edition is version 1.2.0 of https://github.com/HAClinton/erdos99-lean (for Lean 4.33.1, archived at https://doi.org/10.5281/zenodo.25620199), converted to Lean's module system, to Lean 4.37.1 and to Mathlib alone, for the registry Palomar.
It is the same proof with the same certificates, not a second proof. For the newer Lean and Mathlib 106 places in 61 files were repaired, and the ten files with a table packed into one number now write that number out (section 7).

**The question.** Take n points in the plane, no two closer than distance 1, spread as little as possible: their diameter (the largest
distance between two of them) is the least that n such points can have. Must three of the points form an equilateral triangle of side 1?
Paul Erdős asked this for all sufficiently large n ([erdosproblems.com/99](https://www.erdosproblems.com/99)).

**The result.** Yes, for all sufficiently large n. This repository holds a proof in the proof assistant Lean 4, for Lean 4.37.1 and Mathlib v4.37.1.
Lean's kernel, the small program that checks every step, has accepted it in a complete build of this project's 1,143 files from source, on top of the compiled Mathlib. A second type checker, con-ron, has accepted the whole proof as well (section 4).

**What is not claimed.**

- No explicit number: the proof says that some N exists, and gives no value for it. It says nothing about any particular n.
- A third type checker, nanoda, has not been run on this edition.
- No journal has refereed this work. No mathematician has reviewed it.

## 1. The statement

> There is a number N such that the following holds for every n ≥ N. Let A be a set of n points of the plane, any two at distance at least 1 and some two at
> distance exactly 1. Suppose that no set of n points with the same two properties has a smaller diameter. Then A contains three points whose
> three mutual distances are all exactly 1.

It speaks of *every* such optimal set A, not only of one of them.

In Lean it stands in [`Challenge.lean`](Challenge.lean), over Mathlib alone, as `ErdosProblem99.erdos_99`; [`Solution.lean`](Solution.lean) repeats definition and statement word for word and proves them.
It says the same as `Erdos99.erdos_99` of Google DeepMind's [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (file `FormalConjectures/ErdosProblems/99.lean`, commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`), where it stands as an open question without a proof. That the two are equivalent was itself proved in Lean 4.33.1, in a file that isn't part of this repository, since it needs both.
[`Erdos99Lean/PlaneStatement.lean`](Erdos99Lean/PlaneStatement.lean) holds the definitions and the statement of formal-conjectures written out, with credit; the proof works with them.

Two remarks. For n = 0 and n = 1 no set has two points at distance 1, so the hypothesis is never met; that has no weight, since only large n count. For each n ≥ 2 an optimal
set exists, by compactness, so the statement isn't empty; this remark is an argument by hand and isn't part of the Lean proof.

What the theorem does and doesn't answer. One can also put the question with "at least 1" in place of "exactly 1" for the least distance, as the first lines of this page do. For n ≥ 2 that changes nothing: a set whose least distance is larger than 1 can be
shrunk until it is 1, and then has a smaller diameter, so both versions have the same optimal sets (an argument by hand, not part of the Lean proof). The words "for all sufficiently large n" are needed: for n = 4 the answer is no. Among any four points
some three form an angle of at least 90°, so two of the four are at distance at least √2; the unit square attains this and has no equilateral triangle of side 1. For n between such small cases and the unknown N this work says nothing. It also proves only that
there is one triangle; it doesn't say how much of an optimal set looks like a triangular lattice.

## 2. What was known before

- **The question** stands in Erdős's papers "Some problems in number theory, combinatorics and combinatorial geometry" (Math. Pannon. 5, 1994, 261–269) and "Some of my favourite problems in number theory, combinatorics, and geometry"
  (Resenhas IME-USP 2, 1995, 165–186). According to the problem's page, he expected more: that an optimal set has a very large part of its points in common with a triangular lattice. The theorem here doesn't say this.
- **Small sets.** Bateman and Erdős (Amer. Math. Monthly 58, 1951, 306–314) found the least diameters up to n = 7; Bezdek and Fodor (J. Combin. Theory Ser. A 85, 1999, 105–111) settled n = 8.
- **Work of 2026 on large n,** much of it made with AI. These are their authors' claims; we haven't refereed them, and by their own account they leave the problem open.
  - Naveen Stewart ([preprint](https://doi.org/10.5281/zenodo.23387136); in Lean: Erdos-99-Partial, registered as PALOMAR-2026-10-16-000010) proves the statement for those large n that have only finitely many optimal sets up to congruence. A. Das ([preprint](https://doi.org/10.5281/zenodo.22768362)) studies
    the balance of forces in an optimal set and gives reductions.
  - The project erdos99-reduction (Factory Droid) proves in Lean that the problem is equivalent to one inequality, which it leaves open.
  - The reduction to the sets called bare hoops in section 6 is claimed in the draft "Unit triangles in planar sets of least diameter" by Anonymous, by V. Psykovsky ([preprint](https://doi.org/10.5281/zenodo.25114621)) and in the drafts of the GitHub account [Mikarmk](https://github.com/Mikarmk/erdos-99-one-third-bound).
    Lean reductions in the repository of the project [Left to Solve](https://github.com/lefttosolve2/open-math-agents), credited there to the account Stratkoss, lead to two open statements, one of them close to the exclusion of hoops.
  - The archive of C. Davis and contributors ([1337isnot1337/erdos-99](https://github.com/1337isnot1337/erdos-99)) holds, among many notes, two on moving pieces of a rim along a lattice.
  - This proof uses Lean files of Stewart and of erdos99-reduction and follows the anonymous draft in its first step (section 8).
- We know of no earlier valid proof or refutation. We searched the problem's page, arXiv, Zenodo and the public repositories named here, last on 25 December 2026 (the problem's page on the 23rd). That search can have missed something.

## 3. How to check it

You need [elan](https://github.com/leanprover/elan) (Lean's installer), git, about 20 GB of disk and a machine with much memory.

```
git clone https://github.com/HAClinton/erdos99-palomar
cd erdos99-palomar
lake exe cache get               # downloads the compiled Mathlib, a few GB
lake build Challenge             # the statement alone, a minute
lake build Solution              # everything
```

Then put these lines into a file `Check.lean`:

```lean
import Solution
#check @ErdosProblem99.erdos_99
#print axioms ErdosProblem99.erdos_99
```

and run `lake env lean Check.lean`. The last command must print exactly

```
'ErdosProblem99.erdos_99' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the three usual axioms of Lean and Mathlib. An unfinished proof would show `sorryAx` here. (`Challenge.lean` itself holds one `sorry`, on purpose: it is the statement without its proof, and `Solution.lean` doesn't import it.)

**Time and memory.** On one rented Linux machine with 12 cores and 94 GB of memory the build took 4,152 s (about 1 h 10 min), four files at a time, with a peak of about 55 GB for all of them together. The heavy files are the levels of two finite certificates, which the kernel checks by computing. The largest
of them needs about 18 GB of its own, about 21 GB with the library files it reads, and Lake starts several files at once: on a machine with less memory limit how many, for example with `LEAN_NUM_THREADS=2 lake build Solution`. Some imports of the heavy files have no other purpose than to keep too many of them from running at the same time.
The second pass described in section 4 took: `leanexport` 215 s (a file of 1.5 GB), Lean's kernel 12,162 s on one core with 20 GB.

Except for `git clone`, the commands above were run as they stand in an empty folder. Not tested: Windows and macOS.

## 4. What has been checked so far, and by what

- **One clean build.** On 25 December 2026, in an empty folder, `lake exe cache get` fetched the compiled Mathlib (not rebuilt by us), and one plain `lake build Challenge Solution` compiled all 1,143 Lean files with Lean 4.37.1 and ended without an error. The hashes of all files agreed before and after; only this README and `formalization.yaml` have been rewritten since.
- **A second pass of the same kernel.** The whole proof, with everything of Mathlib that it rests on, was written out with `leanexport` and given to Lean's kernel again as one file: accepted. This was done on 24 December with an earlier build, whose files differ from these only in comments, the README, `NOTICE` and `formalization.yaml`; the file written out from the build of 25 December has the same length and hash.
- **A second type checker.** con-ron, which comes with Lean 4.37.1 and which we didn't write, was given the file written out from the build of 25 December (`con-ron --verified --jobs=6`, without naming a single theorem) and accepted it whole: 98,310 declarations, the certificates' levels and Mathlib's part included.
  It took 1 h 57 min with six workers and at most 53,405 MB of memory. An earlier run with eight workers had ended without a verdict at our own memory limit of 60 GB, with nothing refused.
- **nanoda,** a third type checker, has not been run on this edition.
- **The statement** of `Challenge.lean` was proved equivalent, in Lean 4.33.1, to that of formal-conjectures.
- **This edition** was read by a separate AI session that had built none of it. It compared the files with the list of an earlier clean build and, declaration by declaration, with version 1.2.0, and searched all sources for ways round the kernel. It ran no Lean. What it found wrong in the texts has been corrected.
- **Version 1.2.0** was read by a separate AI session that had written none of its Lean files, with damage tests and a search for ways round the kernel; its README says what was done.

These checks were made within this project, not by independent people. Nobody outside the project has repeated the build yet. If you do, please open an issue, whatever the outcome.

## 5. What one must trust

1. *That the sentence says what is meant.* It is short, and section 1 says it in words.
2. *Lean 4.37.1's kernel.* Everyone who relies on mathematics in Lean relies on it.
3. *Its fast arithmetic on very large whole numbers,* which the library GMP computes. This proof leans on it far harder than usual.
4. *Three axioms:* propext, Classical.choice, Quot.sound.
5. *Mathlib as compiled at the pinned version.*
6. *The machine* that did the build.

One needn't trust Lean's tactics, the programs that found the certificates, their floating-point numbers, or any written proof. The kernel checks what those produce, or doesn't need it.

## 6. The idea of the proof

1. Suppose the claim fails for arbitrarily large n. Then for such n there is an optimal set without a unit triangle; choose one with the fewest pairs at distance 1 and, among these, with the fewest pairs at the greatest distance. For large n its pairs at distance 1 are exactly the sides of its convex hull, a polygon with
   all sides of length 1, and every other point lies strictly inside: a "bare hoop".
2. A set with so small a diameter must look like the triangular lattice almost everywhere inside, in one or several directions. A boundary between two directions costs area, and so does a rim that doesn't fit the lattice. Two finite certificates give a lower bound for
   the cost of a boundary per unit of length: at least .198 in every direction, and at least .2049894 straight across the rows (`E99Hoop/Final/Certificate.lean`; how large these two must be: `WaveData.lean`).
3. Comparing with sets built by hand and by computer shows that a set with several directions, or with a wrong rim, wouldn't be optimal. So one lattice direction fills nearly the whole disk.
4. A round rim meets one lattice at every angle. Near one of these angles a rim of unit sides costs more than another rim that one can build there, which contradicts the optimality.

## 7. What is where

| folder or file | content |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statement; the statement with its proof |
| `comparator.json`, `formalization.yaml` | what a registry's checking program reads |
| `E99Hoop/Final/` | `Main.lean`: the theorem from what it needs of the waves (`WaveData.lean`), without any data; `Certificate.lean`: that this holds, the only file that names the certificates |
| `E99Hoop/SecOne`, `LargeCell`, `Close` | step 1, the reduction to the bare hoop |
| `E99Hoop/Lattice`, `Delaunay`, `Limit`, `Dens` | lattices in a set, limits, costs as densities |
| `E99Hoop/Wave`, `Cert`, `Sound`, `Poly` | the lower bound for the costs, and why a finite certificate proves it |
| `E99Hoop/Slim` | the two certificates (`Slim/S04/Dat`: their data and part of the evaluations; `Slim/W6/Fast` and `Slim/W6/Tip`: the other evaluations), the functions that check them, and shorter ways for parts of steps 3 and 4. Ten files in `Slim/S02` hold a table packed into one whole number of 3 to 19 million binary digits, written out in pieces by a script; the kernel proves in the same file that the number is the table's encoding, so the script needn't be trusted |
| `E99Hoop/Wall` | flat walls and what they cost |
| `E99Hoop/Exchange`, `Block`, `Rim`, `Corner`, `Cut`, `ShortRun`, `Zigzag`, `Box`, `Price` | the comparisons of steps 3 and 4 |
| `E99Hoop/Interfaces` | the statements that join the parts |
| `Erdos99Lean/` | the basic definitions, and general facts on convex polygons, plane graphs and packings |
| `Reduction/`, `SkeletonChain/` | fifteen files of another project, converted to Lean's module system and to Lean 4.37.1 ([`NOTICE`](NOTICE)) |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | the Lean project: Lean 4.37.1 and Mathlib v4.37.1 at a fixed commit |

The comments in the Lean files are working notes. Some name internal files, runs and reviews of the project that aren't published here, or say that a file was built against formal-conjectures on Lean 4.33.1: that was so for the edition this one comes from.
A comment at the head of a file may describe an earlier state of the work; only the Lean code counts.

## 8. Sources and credits

- **The statement:** formal-conjectures, Google DeepMind (Apache-2.0).
- **`Reduction/` and `SkeletonChain/`:** [erdos99-reduction](https://github.com/factory-ahmet-demirbas/erdos99-reduction), prepared by AI agents (Factory Droid), which contains and adapts text of
  [Erdos-99-Partial](https://github.com/Naveen18888/Erdos-99-Partial) by Naveen Stewart (both Apache-2.0). A few files of ours adapt proofs of the same project; [`NOTICE`](NOTICE) lists them.
- **The reduction to the bare hoop** follows the draft "Unit triangles in planar sets of least diameter" by Anonymous, December 2026, CC BY 4.0, in the repository
  [Bruhder101/erdos-99-partial-results](https://github.com/Bruhder101/erdos-99-partial-results) (commit `535ca0edd228`). It has been rewritten and changed.
- A written proof of the same theorem, with other certificates, stands in the folder `text/` of version 1.2.0. The Lean theorem doesn't rest on it. Its Appendix B names what else was used, among it notes in the archive of C. Davis and contributors ([1337isnot1337/erdos-99](https://github.com/1337isnot1337/erdos-99), commit `ded68be58d3b`) and logs of the Factory project.
- Lean and [Mathlib](https://github.com/leanprover-community/mathlib4).

Details and licences: [`NOTICE`](NOTICE).

## 9. How AI was used

- The mathematics, the Lean code, the certificates and the texts of this repository were produced by AI systems, mainly Anthropic's Claude models, working under the author's direction between 29 November and 25 December 2026.
- OpenAI's Codex, asked by the author, contributed parts of the mathematics that Appendix B of that written proof names, and read most of an earlier version of that proof.
- Google's Gemini was also asked about partial questions during the work. Some of its results were read while the proof was planned; by our records none of them is used in the proof.
- The author chose the problem, set the goals and the rules of checking, decided at the main points, and is responsible for what is published here.
- The author is not a professional mathematician and has not personally checked the mathematics; the claim rests on Lean's kernel, as sections 4 and 5 say.
- No AI system is an author.

## 10. Licence

Our own files are under the Apache License, Version 2.0 ([`LICENSE`](LICENSE)). Anyone may use, change and share them, also commercially, if they keep the licence and the notices and say what they changed; there is no warranty.
[`NOTICE`](NOTICE) says which parts come from others and under which licences.
