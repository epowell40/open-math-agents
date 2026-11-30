# Preparing the project imports for the seven-copy replay

The proof uses fourteen merged reduction files from Left to Solve. The setup below builds those fourteen files in dependency order. It checks each file against its exact Git fingerprint and keeps the project checkout untouched. The original Erdős problem comes from the project's pinned formal-conjectures revision. [Project snapshot](https://github.com/lefttosolve2/open-math-agents/tree/87114239b2c3612d15a2d62a0e82ecb70e725756) · [Pinned formal-conjectures revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) · [Import builder](prepare_project_imports.py)

Use Linux, Git, Python 3.10 or newer with SymPy, GNU coreutils, and elan. Download this research directory. Unpack the earlier supporting proofs using the instructions in the main replay note. [Seven-copy replay and earlier sources](SevenReplay.md)

Use an empty directory for the following two checkouts. Set the three absolute paths to your downloaded research directory, unpacked earlier sources, and the directory where you want to store the build.

```sh
export SEVEN_PACKAGE=/absolute/path/to/erdos1052-seven-factor-proof
export SEVEN_PRIOR=/absolute/path/to/unpacked-earlier-sources
export SEVEN_BUILD=/absolute/path/to/new-build
git clone --filter=blob:none https://github.com/lefttosolve2/open-math-agents
git -C open-math-agents checkout --detach 87114239b2c3612d15a2d62a0e82ecb70e725756
export SEVEN_PROJECT="$(cd open-math-agents && pwd)"
git clone https://github.com/google-deepmind/formal-conjectures
cd formal-conjectures
git checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
lake build 'FormalConjectures.ErdosProblems.«1052»'
lake env bash
```

In that Lake shell, run the following commands. The first command requires an empty imports directory. The replay can resume in its existing work directory after an interruption. Set the number of simultaneous jobs to suit available memory.

```sh
python3 "$SEVEN_PACKAGE/prepare_project_imports.py" \
  --project "$SEVEN_PROJECT" --work "$SEVEN_BUILD/imports"
export LEAN_PATH="$SEVEN_BUILD/imports:$LEAN_PATH"
python3 "$SEVEN_PACKAGE/replay_seven_kernel.py" \
  --prior-sources "$SEVEN_PRIOR" --work "$SEVEN_BUILD/proof" --jobs 4
```

The generator verifies the search data against the published fingerprints. Lean then checks the individual proofs and both conclusions. The sample option in the main replay note exercises only the first four pieces.
