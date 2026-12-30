# Measure

Flood fills the biome located at a given coordinate and measures the size in both 1:4 cells and blocks^2 (cells * 16). 
Specify any coordinates inside the biome you're measuring and whatever biome exists at that point will be measured and output.
Bridges rivers based on what biome would exist if the river didn't exist. Because of this, rivers are only ever bridged across never along.
Also, because of this no border tolerance is needed leading to much more accurate measurements.

## Build

Settings to adjust in the #defines before compiling:

    THREADS     Worker threads, 0 (default) for as many as your PC has
    BG_COLOR    Background color of the images, 0x000000 for black (default), 0xFFFFFF for white, or any other hex code you'd like
    SIDE_TEXT   VERTICAL (default), turns the height label to read upward inside its bracket, HORIZONTAL keeps it flat

MSYS2/MinGW on Windows, or Linux:

    make

The program works on any PC of the same kind (x86-64 for example), and uses AVX2 if the processor has it.

`make check` tests the fast way biomes are looked up (fast.c and tile.c). It calculates the constants in there again, and compares the result with cubiomes, cell by cell, on random and extreme places in random worlds. It takes about a minute and should end with 0 differences.

## Proof

[proof](proof) has a proof in [Lean](https://lean-lang.org) that the fast way counts the right cells: for any seed, height and starting point, when a measurement finishes without reaching the limit of 300 million cells, its size is exactly the number of connected cells that cubiomes would find by checking them one by one.

It is about a model of the C code, a version of its calculations written in Lean. These things are only tested:

- that the C code does the same as the model. Building the proof compares the constants and tables, and runs both on thousands of the same inputs
- that cubiomes, with the changes in lib, finds the same biomes as the game
- how the noises are made from the seed, what threads do at the same time, and most of the memory use
- images and biome maps

Some compilers do a multiplication and an addition in one step. The proof allows that if they do it everywhere a product is used, which is not checked for each compiler.

To check it yourself, install [elan](https://github.com/leanprover/elan) and run `make` in the proof folder. It takes about 5 to 10 minutes, 2 GB of memory and 4 GB of disk space, most of that for Lean. What exactly is proven and assumed is at the top of [MeasureProof.lean](proof/MeasureProof.lean).

## Usage

    ./measure.exe <seed> [x z] [LB] [y] [img] [ring <radius> | box <side>]
    ./measure.exe list <file>

    Seed             World Seed
    X Z              Coords of a point inside the biome you want measured, defaults to 0 0 if only a seed is given
    LB               Add this if measuring something in Large Biomes mode
    Y                Y level to sample at, defaults to 256. Specify for cave biomes, e.g. 0 or -64 (a single number after the seed is the Y level at 0 0)
    img/img4/img16   Flag to save images of the connected biome, see below (img4 or img16 to pick the scale)
    ring/box         Saves the biome map centered on the coords with a red ring (radius) or box (side length) in blocks
    list             Measures every line of a text file, see Batch below

Every measurement is also written to `measure_results.txt` in the folder you run it from:

    Seed: 2147416166582 | Coords: 0 0 | Biome: Badlands | 1:4 Size: 853706 | Blocks^2 Size: 13659296

## Version

Everything is measured with the biomes of Minecraft 26.4 (they are the same in 26.4.1), including Ice Caves. The sizes match the game's own biome source.

Records that were measured with an older version of this tool can come out a little different, typically by 0.03% (the median of 600 random patches is 7 cells, in Large Biomes 53). Now and then a narrow connection opens or closes, and then the size changes a lot. This is what changed:

- Ice Caves are new in 26.4.
- Since 26.4 Dripstone Caves and Sulfur Caves only generate up to a humidity of 0.7, so they can be a lot smaller than before.
- Since 26.4 the upper end of a biome's climate range no longer belongs to it.
- Since 26.3 the game adds up its climate noise in floats. Older versions of this tool used doubles, like the game did up to 26.2. cubiomes still does, so its sizes can be off by some cells.

Every cell is looked up on its own. In a real world the game keeps the last biome it found when two are exactly equally near, so there a few cells can differ, depending on the order the chunks were generated in.

## Images

With `img`, two PNGs of the same area are saved in an `images` folder where you run it from:

- `<seed>_<Biome>_map.png`: The normal biome map of the same area, framed by the background color.
- `<seed>_<Biome>_only.png`: Only the measured biome on the background color (black by default). Bridged cells stay their own color so you can see where the biome connects.

Both have the seed and coords in the top left, the size in the top right, and the biome's width and height in blocks along the left and bottom. The labels use the [Monocraft](https://github.com/IdreesInc/Monocraft) font (lib/font.h, OFL license in lib/OFL.txt).

Scale for both is 1:4 (a pixel per 4 blocks) by default with a 256 block border on all sides. If that would be over 8192 pixels across (`IMG_MAX`) the scale changes to 1:16, or 1:64 if the image goes above 8192 pixels in 1:16 scale.

At 1:16 and 1:64 a pixel is the biome of the cell in its middle, without the small local distortion of the biome borders.

Use the `img4` flag to generate the entire image in 1:4 scale no matter the size, and `img16` to only generate with 1:16 scale.

LB and Y levels go in the file names (`_LB`, `_y-64`).

With `ring` or `box` the biome map is saved centered on the coords you gave, with the same border as the other images, as `<seed>_<Biome>_ring2332.png` or `<seed>_<Biome>_box5000.png`. `img` isn't needed for these. The box side works the same as cubiomes-viewer's centered square, so `box 5000` reaches 2500 blocks in each direction.

## Batch

`./measure.exe list seeds.txt` measures every line of seeds.txt, one measurement per line written the same way as the normal command without the `./measure.exe`.
So a .txt file for batch measuring can use any of these formats for example:

    2147416166582
    1106030000022708926 11470050 23002448 img
    -3677363685801260643 -8820998 -13743929 -64
    1106500446090561476 -187465 -105160 LB ring 5000

Lines that don't start with a seed are skipped. Several lines are measured at the same time, but the results are always written in the order of the file.

## Examples:

     ./measure.exe 1106030000022708926 11470050 23002448
     Biome: Ocean | 1:4 Size: 1225551 | Blocks^2 Size: 19608816

     ./measure.exe -3677363685801260643 -8820998 -13743929 -64
     Biome: Deep Dark | Y=-64 | 1:4 Size: 3345322 | Blocks^2 Size: 53525152

     ./measure.exe 1106500446090561476 -187465 -105160 LB
     Biome: Desert LB | 1:4 Size: 63699897 | Blocks^2 Size: 1019198352

     ./measure.exe -1757248279604625080 0 0 LB 0
     Biome: Dripstone Caves LB | Y=0 | 1:4 Size: 22039683 | Blocks^2 Size: 352634928

     ./measure.exe 2891127533490335013 -1845 -1912 -15
     Biome: Ice Caves | Y=-15 | 1:4 Size: 74968 | Blocks^2 Size: 1199488

     ./measure.exe 2147416166582 0 0 img
     Biome: Badlands | 1:4 Size: 853706 | Blocks^2 Size: 13659296
     Images: images/2147416166582_Badlands_only.png, images/2147416166582_Badlands_map.png (1:4, 3670x1770)

     ./measure.exe 3437289040000199328 ring 2332
     Biome: River | 1:4 Size: 562 | Blocks^2 Size: 8992
     Image: images/3437289040000199328_River_ring2332.png (1:4, 1297x1297)

     ./measure.exe 3437289040000199328 3252345 897567 LB box 5000
     Biome: Old Growth Spruce Taiga LB | 1:4 Size: 56787 | Blocks^2 Size: 908592
     Image: images/3437289040000199328_Old_Growth_Spruce_Taiga_LB_box5000.png (1:4, 1381x1381)
